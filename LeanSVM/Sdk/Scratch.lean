/-
  LeanSVM.Sdk.Scratch
  `svm_scratch`: named regions of one stack allocation.

  A pointer from `stackAlloc` may not escape the function that allocated it, so a program that
  needs working memory allocates one region in its entrypoint and passes it down, and every
  function addresses it by offset. Written by hand, the offsets drift and regions overlap
  silently.

      svm_scratch Scratch where
        | hash   : 32
        | digits : 35
        | ends   : WOTS_SIG_BYTES

  lays the fields out in order, each at the next multiple of 8 (so word loads and syscall
  descriptors stay aligned), and declares `Scratch.hash : UInt64` (its offset),
  `Scratch.hash_LEN` (its size) for each field, and `Scratch.SIZE` (the bytes to allocate). The
  sizes are evaluated at compile time; `Scratch.SIZE` is refused above 4,096 bytes, the frame
  sBPF gives each call.
-/
import Lean

namespace LeanSVM.Scratch

open Lean Elab Command Term Meta

/-- sBPF's stack frame per call, in bytes. -/
def FRAME_BYTES : Nat := 4096
/-- Field alignment: an sBPF word. -/
def ALIGN_BYTES : Nat := 8

declare_syntax_cat svmScratchField
syntax (docComment)? "| " ident " : " term : svmScratchField

/-- Declare named, 8-byte-aligned regions of one stack allocation. -/
syntax (name := svmScratch) (docComment)? "svm_scratch " ident " where" (colGt svmScratchField)+ :
  command

/-- Evaluate a closed `UInt64` or `Nat` size at compile time. -/
private def evalSize (size : Term) : CommandElabM Nat := liftTermElabM do
  let e ← elabTerm size none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let type ← whnf (← inferType e)
  if e.hasFVar || e.hasMVar then
    throwErrorAt size "svm_scratch: a size must be a closed expression{indentExpr e}"
  if type.isConstOf ``UInt64 then
    let n ← unsafe evalExpr UInt64 (mkConst ``UInt64) e
    pure n.toNat
  else if type.isConstOf ``Nat then
    unsafe evalExpr Nat (mkConst ``Nat) e
  else
    throwErrorAt size "svm_scratch: a size must be a UInt64 or a Nat, found{indentExpr type}"

private def alignUp (n : Nat) : Nat := (n + ALIGN_BYTES - 1) / ALIGN_BYTES * ALIGN_BYTES

private def literal (n : Nat) : Term := Syntax.mkNumLit (toString n)

@[command_elab svmScratch] def elabSvmScratch : CommandElab := fun stx => do
  match stx with
  | `($[$doc?:docComment]? svm_scratch $type:ident where $fields:svmScratchField*) =>
    let mut offset := 0
    for field in fields do
      match field with
      | `(svmScratchField| $[$fieldDoc?:docComment]? | $name:ident : $size:term) =>
        let bytes ← evalSize size
        if bytes == 0 then
          throwErrorAt size "svm_scratch: a field needs at least one byte"
        offset := alignUp offset
        let offsetName := mkIdentFrom name (type.getId ++ name.getId)
        let lenName := mkIdentFrom name (type.getId ++ name.getId.appendAfter "_LEN")
        elabCommand (← `($[$fieldDoc?:docComment]? abbrev $offsetName : UInt64 := $(literal offset)))
        elabCommand (← `(abbrev $lenName : UInt64 := $(literal bytes)))
        offset := offset + bytes
      | _ => throwUnsupportedSyntax
    let size := alignUp offset
    if size > FRAME_BYTES then
      throwErrorAt type "svm_scratch: {size} bytes do not fit in a {FRAME_BYTES}-byte stack frame"
    let sizeName := mkIdentFrom type (type.getId ++ `SIZE)
    elabCommand (← `($[$doc?:docComment]? abbrev $sizeName : UInt64 := $(literal size)))
  | _ => throwUnsupportedSyntax

end LeanSVM.Scratch
