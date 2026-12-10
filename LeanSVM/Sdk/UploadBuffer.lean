/-
  LeanSVM.Sdk.UploadBuffer
  Inputs larger than a transaction, written in chunks into an account.

  A post-quantum signature, a zero-knowledge proof or a batch of Merkle leaves does not fit in
  one transaction (1,232 bytes legacy, 4,096 bytes v1). The client creates an account owned by
  the program, writes the input into it in chunks, has the program read it from there, and closes
  it to get the rent back. This module is those three instructions' logic; the program chooses
  their tags and its magic number.

  Layout of the account's data:

  | Offset | Bytes | Field |
  |---|---|---|
  | 0  | 4  | magic: 0 until the first write, the program's magic once claimed, `CLOSED` after `close` |
  | 8  | 32 | authority: the key that made the first write; only it may write or close |
  | 40 | …  | payload |

  The first write claims the buffer for its signer. Create the account and make the first write
  in one transaction, so nobody can claim it in between.
-/
import LeanSVM.Input

namespace LeanSVM.UploadBuffer

abbrev MAGIC_OFFSET : UInt64 := 0
abbrev AUTHORITY_OFFSET : UInt64 := 8
abbrev PAYLOAD_OFFSET : UInt64 := 40
/-- The magic a closed buffer holds until the runtime removes it at the end of the transaction,
so it cannot be claimed again or read in the meantime. -/
abbrev CLOSED : UInt32 := 0xFFFFFFFF
/-- Bytes of `Write`'s arguments before the data: the payload offset, `u32` little-endian. -/
abbrev WRITE_HEADER_BYTES : UInt64 := 4

/-- Claim an unclaimed buffer for `authority`, or require that `authority` already holds it. -/
@[inline] def claimOrCheck (header : Ptr) (authority : AccountView) (magic : UInt32)
    (wrongAuthority : UInt64) : SolanaM Unit := do
  let current ← loadU32 header MAGIC_OFFSET
  if current == 0 then
    storeU32 header MAGIC_OFFSET magic
    pubkeyCopy (header + AUTHORITY_OFFSET) (AccountView.keyPtr authority)
  else
    SolanaM.require (current == magic) Err.invalidAccountData
    requireKeyEq (header + AUTHORITY_OFFSET) (AccountView.keyPtr authority) wrongAuthority

/-- `Write`: copy `args = [offset u32][bytes]` into the payload at `offset`, claiming the buffer
on first use. Fails with `outOfBounds` past the payload's end, and with `wrongAuthority` when the
signer is not the one that claimed the buffer. -/
@[inline] def write (buffer authority : AccountView) (programId : Ptr) (args : ByteSlice)
    (magic : UInt32) (outOfBounds wrongAuthority : UInt64) : SolanaM Unit := do
  requireNonDup authority
  requireWritable buffer
  requireSigner authority
  requireKeyEq (AccountView.ownerPtr buffer) programId Err.illegalOwner
  let dataLen ← AccountView.dataLen buffer
  SolanaM.require (dataLen >= PAYLOAD_OFFSET) Err.invalidAccountData
  SolanaM.require (args.len >= WRITE_HEADER_BYTES) Err.invalidInstructionData
  let offset := (← loadU32 args.ptr 0).toUInt64
  let len := args.len - WRITE_HEADER_BYTES
  let room := dataLen - PAYLOAD_OFFSET
  SolanaM.require (offset <= room && len <= room - offset) outOfBounds
  let header := AccountView.dataPtr buffer
  claimOrCheck header authority magic wrongAuthority
  memcpy (header + PAYLOAD_OFFSET + offset) (args.ptr + WRITE_HEADER_BYTES) len

/-- The payload of a claimed buffer this program owns: its pointer and length. -/
@[inline] def payload (buffer : AccountView) (programId : Ptr) (magic : UInt32) :
    SolanaM ByteSlice := do
  requireKeyEq (AccountView.ownerPtr buffer) programId Err.illegalOwner
  let dataLen ← AccountView.dataLen buffer
  SolanaM.require (dataLen >= PAYLOAD_OFFSET) Err.invalidAccountData
  let header := AccountView.dataPtr buffer
  SolanaM.require ((← loadU32 header MAGIC_OFFSET) == magic) Err.uninitializedAccount
  pure { ptr := header + PAYLOAD_OFFSET, len := dataLen - PAYLOAD_OFFSET }

/-- `Close`: move the buffer's lamports to `recipient` and mark it closed; the runtime deletes an
account left with no lamports at the end of the transaction. Only the buffer's authority may
close it. The accounts are at indices 0 (buffer), 1 (authority) and 2 (recipient); the recipient
may be the authority itself, which the runtime passes as a duplicate of index 1. -/
@[inline] def close (buffer authority recipient : AccountView) (programId : Ptr) (magic : UInt32)
    (wrongAuthority : UInt64) : SolanaM Unit := do
  -- A duplicate entry is an 8-byte stub: reading its flags or lamports would read other memory,
  -- so resolve it to the entry it repeats, and refuse any duplicate of the buffer.
  requireNonDup authority
  let recipient ← AccountView.resolveDup recipient 1 authority
  requireWritable buffer
  requireWritable recipient
  requireSigner authority
  let _ ← payload buffer programId magic
  let header := AccountView.dataPtr buffer
  requireKeyEq (header + AUTHORITY_OFFSET) (AccountView.keyPtr authority) wrongAuthority
  storeU32 header MAGIC_OFFSET CLOSED
  let total ← checkedAdd64 (← AccountView.lamports recipient) (← AccountView.lamports buffer)
  AccountView.setLamports recipient total
  AccountView.setLamports buffer 0

end LeanSVM.UploadBuffer
