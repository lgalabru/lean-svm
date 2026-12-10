/-
  Examples.UploadHash
  Regression for `LeanSVM.Sdk`: a program that takes an input larger than a transaction through an
  upload buffer, hashes it with a constant prefix without copying, and reports its own errors with
  `svm_errors`. It must compile and pass `--certify`.

  | Tag | Instruction | Accounts | Data after the tag |
  |---|---|---|---|
  | 0 | Write | buffer `[writable]`, authority `[signer]` | offset `u32`, bytes |
  | 1 | Check | buffer | expected SHA-256 of `"upload" ‖ payload` (32) |
  | 2 | Close | buffer `[writable]`, authority `[signer]`, recipient `[writable]` | — |
-/
import LeanSVM

open LeanSVM

namespace Examples.UploadHash

abbrev MAGIC : UInt32 := 0x55504c44 -- "UPLD"

svm_errors UploadError where
  /-- The payload does not hash to the expected digest. -/
  | digestMismatch = 1
  | writeOutOfBounds = 2
  | wrongAuthority = 3

example : UploadError.codes = [("digestMismatch", 1), ("writeOutOfBounds", 2), ("wrongAuthority", 3)] := rfl

svm_scratch Scratch where
  /-- `"upload"`, hashed before the payload. -/
  | tag : 6
  | digest : 32
  | slices : 2 * Slices.DESCRIPTOR_BYTES

example : Scratch.digest = 8 ∧ Scratch.slices = 40 ∧ Scratch.SIZE = 72 := by decide

def check (buffer : AccountView) (programId : Ptr) (expected : Ptr) : SolanaM Unit := do
  let payload ← UploadBuffer.payload buffer programId MAGIC
  let scratch ← stackAlloc Scratch.SIZE
  storeU32 scratch Scratch.tag 0x6f6c7075 -- "uplo"
  storeU8 scratch (Scratch.tag + 4) 0x61   -- "a"
  storeU8 scratch (Scratch.tag + 5) 0x64   -- "d"
  let slices := scratch + Scratch.slices
  Slices.set slices 0 (scratch + Scratch.tag) Scratch.tag_LEN
  Slices.set slices 1 payload.ptr payload.len
  Slices.sha256 slices 2 (scratch + Scratch.digest)
  let same ← eq16 (scratch + Scratch.digest) expected
  let sameHigh ← eq16 (scratch + Scratch.digest + 16) (expected + 16)
  SolanaM.require (same && sameHigh) UploadError.digestMismatch.err

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  let args : LeanSVM.ByteSlice := { ptr := ix.ptr + 1, len := ix.len - 1 }
  if tag == 0 then
    let (buffer, authority, _, programId) ← Input.parse2 input
    UploadBuffer.write buffer authority programId args MAGIC
      UploadError.writeOutOfBounds.err UploadError.wrongAuthority.err
  else if tag == 1 then
    let (buffer, _, programId) ← Input.parse1 input
    SolanaM.require (args.len == 32) Err.invalidInstructionData
    check buffer programId args.ptr
  else if tag == 2 then
    let (buffer, authority, recipient, _, programId) ← Input.parse3 input
    UploadBuffer.close buffer authority recipient programId MAGIC UploadError.wrongAuthority.err
  else
    SolanaM.fail Err.invalidInstructionData

section Checks
/-- error: svm_errors: code 2 is used twice -/
#guard_msgs in
svm_errors Twice where
  | first = 2
  | second = 2

/-- error: svm_errors: code 0 is reserved (Err.custom 0 is not a custom error) -/
#guard_msgs in
svm_errors Zero where
  | zero = 0

/-- error: svm_scratch: 4104 bytes do not fit in a 4096-byte stack frame -/
#guard_msgs in
svm_scratch TooBig where
  | small : 8
  | large : 4096

open Lean Elab Command in
run_cmd do
  match LeanSVM.Compiler.compileEntrypointCertified (← getEnv) ``entrypoint with
  | .error e => throwError s!"REGRESSION: LeanSVM.Sdk program failed --certify: {e}"
  | .ok cert =>
    unless cert.lowerValid && cert.optValid && cert.refinementValid do
      throwError "REGRESSION: LeanSVM.Sdk program is not fully certified"
end Checks

end Examples.UploadHash
