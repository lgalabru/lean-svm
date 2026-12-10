/-
  LeanSVM.Const
  `svm_const`: a `UInt64` constant computed at compile time from a `Nat` expression.

  The compiler lowers what a definition computes at run time. A constant written as
  `SIG_LEN.toUInt64`, where `SIG_LEN` sums a list, would compute that sum on chain (and is
  refused, since lists have no sBPF representation). Programs therefore repeat each size as a
  literal and check it by hand.

      svm_const SIG64 := SIG_LEN

  evaluates `SIG_LEN` while elaborating, refuses values that do not fit in 64 bits, and emits

      abbrev SIG64 : UInt64 := 5646
      theorem SIG64.toNat_eq : SIG64.toNat = SIG_LEN := by decide

  so the program uses a literal and the link to the specification is checked in the kernel.
  The value must be decidable by `decide` (closed arithmetic over definitions that reduce).
-/
import Lean

namespace LeanSVM.Const

open Lean Elab Command Term Meta

/-- `svm_const NAME := e` defines `NAME : UInt64` as the literal value of the `Nat` expression `e`,
evaluated at compile time, and proves `NAME.toNat_eq : NAME.toNat = e`. -/
syntax (name := svmConst) (docComment)? "svm_const " ident " := " term : command

/-- Evaluate a closed `Nat` expression while elaborating. -/
private def evalNat (value : Term) : CommandElabM Nat := liftTermElabM do
  let e ← elabTermEnsuringType value (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then
    throwErrorAt value "svm_const: the value must be a closed expression{indentExpr e}"
  unsafe evalExpr Nat (mkConst ``Nat) e

@[command_elab svmConst] def elabSvmConst : CommandElab := fun stx => do
  match stx with
  | `($[$doc?:docComment]? svm_const $name:ident := $value:term) =>
    let n ← evalNat value
    if n ≥ 2 ^ 64 then
      throwErrorAt value "svm_const: {n} does not fit in UInt64"
    let literal := Syntax.mkNumLit (toString n)
    let theoremName := mkIdentFrom name (name.getId ++ `toNat_eq)
    elabCommand (← `($[$doc?:docComment]? abbrev $name : UInt64 := $literal))
    elabCommand (← `(theorem $theoremName : ($name).toNat = $value := by decide))
  | _ => throwUnsupportedSyntax

end LeanSVM.Const
