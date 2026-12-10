/-
  LeanSVM.Sdk.Bytes
  Fixed-width byte loads, stores, copies and comparisons.

  Every width is part of the function's name, never a parameter: lean-svm's soundness gate
  requires each offset into the stack to be bounded at compile time, and a width passed as an
  argument is not. Big-endian helpers serve formats defined over byte strings (hash inputs,
  FIPS address encodings); the little-endian ones are `loadU32` and friends in `Runtime`.
-/
import LeanSVM.Runtime

namespace LeanSVM

/-- Store the low 16 bits of `x` at `ptr`, big-endian. -/
@[inline] def storeBe16 (ptr : Ptr) (x : UInt64) : SolanaM Unit := do
  storeU8 ptr 0 (x >>> 8).toUInt8
  storeU8 ptr 1 x.toUInt8

/-- Store the low 32 bits of `x` at `ptr`, big-endian. -/
@[inline] def storeBe32 (ptr : Ptr) (x : UInt64) : SolanaM Unit := do
  storeU8 ptr 0 (x >>> 24).toUInt8
  storeU8 ptr 1 (x >>> 16).toUInt8
  storeU8 ptr 2 (x >>> 8).toUInt8
  storeU8 ptr 3 x.toUInt8

/-- Store `x` at `ptr` on 8 bytes, big-endian. -/
@[inline] def storeBe64 (ptr : Ptr) (x : UInt64) : SolanaM Unit := do
  storeBe32 ptr (x >>> 32)
  storeBe32 (ptr + 4) x

/-- The 2-byte big-endian number at `ptr`. -/
@[inline] def loadBe16 (ptr : Ptr) : SolanaM UInt64 := do
  pure (((← loadU8 ptr 0).toUInt64 <<< 8) ||| (← loadU8 ptr 1).toUInt64)

/-- The 4-byte big-endian number at `ptr`. -/
@[inline] def loadBe32 (ptr : Ptr) : SolanaM UInt64 := do
  pure (((← loadU8 ptr 0).toUInt64 <<< 24) ||| ((← loadU8 ptr 1).toUInt64 <<< 16)
    ||| ((← loadU8 ptr 2).toUInt64 <<< 8) ||| (← loadU8 ptr 3).toUInt64)

/-- The 7-byte big-endian number at `ptr`, as FIPS 205 reads a tree index. -/
@[inline] def loadBe56 (ptr : Ptr) : SolanaM UInt64 := do
  let high := (((← loadU8 ptr 0).toUInt64 <<< 16) ||| ((← loadU8 ptr 1).toUInt64 <<< 8)
    ||| (← loadU8 ptr 2).toUInt64)
  pure ((high <<< 32) ||| (← loadBe32 (ptr + 3)))

/-- The 8-byte big-endian number at `ptr`. -/
@[inline] def loadBe64 (ptr : Ptr) : SolanaM UInt64 := do
  pure (((← loadBe32 ptr) <<< 32) ||| (← loadBe32 (ptr + 4)))

/-- Copy 16 bytes from `src` to `dst`, as two word moves. -/
@[inline] def copy16 (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst 0 (← loadU64 src 0)
  storeU64 dst 8 (← loadU64 src 8)

/-- Copy 32 bytes from `src` to `dst`, as four word moves. -/
@[inline] def copy32 (dst src : Ptr) : SolanaM Unit := do
  copy16 dst src
  copy16 (dst + 16) (src + 16)

/-- Whether the 16 bytes at `a` and `b` are equal. -/
@[inline] def eq16 (a b : Ptr) : SolanaM Bool := do
  let w0 := (← loadU64 a 0) == (← loadU64 b 0)
  let w1 := (← loadU64 a 8) == (← loadU64 b 8)
  pure (w0 && w1)

end LeanSVM
