/-
  LeanSVM.Sdk.Slices
  Hashing several byte ranges without copying them together.

  `sol_sha256`, `sol_keccak256` and `sol_blake3` take an array of `(ptr, len)` descriptors, 16
  bytes each, and hash the ranges in order. A program keeps the array in its own memory (a stack
  region, usually) and fills the descriptors it needs before each call; descriptors that stay the
  same between calls, such as a constant prefix, are written once.

      Slices.set slices 0 prefix PREFIX_LEN   -- once
      Slices.set slices 1 msg msgLen          -- per call
      Slices.sha256 slices 2 out              -- 32 bytes at `out`
-/
import LeanSVM.Runtime

namespace LeanSVM.Slices

/-- Bytes of one `(ptr, len)` descriptor. -/
abbrev DESCRIPTOR_BYTES : UInt64 := 16

/-- Set descriptor `k` of the array at `slices` to the `len` bytes at `ptr`. -/
@[inline] def set (slices : Ptr) (k ptr len : UInt64) : SolanaM Unit := do
  storeU64 slices (k * DESCRIPTOR_BYTES) ptr
  storeU64 slices (k * DESCRIPTOR_BYTES + 8) len

/-- SHA-256 of the first `count` ranges, 32 bytes into `out`. A syscall failure means a range
is outside the program's memory: the instruction fails with `invalidArgument`. -/
@[inline] def sha256 (slices count out : Ptr) : SolanaM Unit := do
  let rc ← LeanSVM.sha256 slices count out
  SolanaM.require (rc == 0) Err.invalidArgument

/-- Keccak-256 of the first `count` ranges, 32 bytes into `out`. -/
@[inline] def keccak256 (slices count out : Ptr) : SolanaM Unit := do
  let rc ← LeanSVM.keccak256 slices count out
  SolanaM.require (rc == 0) Err.invalidArgument

/-- BLAKE3 of the first `count` ranges, 32 bytes into `out`. -/
@[inline] def blake3 (slices count out : Ptr) : SolanaM Unit := do
  let rc ← LeanSVM.blake3 slices count out
  SolanaM.require (rc == 0) Err.invalidArgument

end LeanSVM.Slices
