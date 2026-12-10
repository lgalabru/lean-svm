/-
  LeanSVM.Loop
  `svm_for`: a bounded loop the compiler lowers to an sBPF loop, without termination boilerplate.

  The compiler turns tail recursion into a loop, but each such definition needs a termination
  proof, so programs repeat the same five lines for every loop. Library combinators such as
  `forRange` take a closure and are not lowered. This command writes the tail recursion and its
  termination proof:

      svm_for chain (scratch P value : Ptr) (layer tree leaf i : UInt64) from j below CHAIN_END do
        setAdrs scratch layer tree .chain leaf i j
        th scratch P value N64 value

  expands to

      def chain (scratch P value : Ptr) (layer tree leaf i : UInt64) (j : UInt64) : SolanaM Unit := do
        if _h : j < CHAIN_END then
          setAdrs scratch layer tree .chain leaf i j
          th scratch P value N64 value
          chain scratch P value layer tree leaf i (j + 1)
        else pure ()
      termination_by CHAIN_END.toNat - j.toNat
      decreasing_by exact LeanSVM.Loop.measure_dec ‹_›

  The counter is the last parameter, so a call passes its start: `chain … i d` runs `j = d … 14`.
  The bound may mention the parameters (`below height`); it is re-read on every iteration.
  It is parsed as an argument, so anything longer than a name or literal needs parentheses
  (`below (n + 1)`): otherwise the `do` block would be read as an argument of the bound.
-/
import Lean
import LeanSVM.Runtime

namespace LeanSVM.Loop

/-- A `UInt64` below some bound can be incremented without wrapping. -/
theorem toNat_succ_of_lt {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [UInt64.toNat_add]
  have : (1 : UInt64).toNat = 1 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]

/-- The termination measure of an ascending `UInt64` loop decreases on each step. -/
theorem measure_dec {i n : UInt64} (h : i < n) :
    n.toNat - (i + 1).toNat < n.toNat - i.toNat := by
  rw [toNat_succ_of_lt h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

open Lean Elab Command

/-- `svm_for f binders* from i below bound do body` defines the tail-recursive `SolanaM Unit` loop
`f binders* (i : UInt64)` that runs `body` for `i` from the value passed in up to `bound - 1`. -/
syntax (name := svmFor) (docComment)? "svm_for " ident (ppSpace bracketedBinder)*
  " from " ident " below " term:max " do " doSeq : command

@[command_elab svmFor] def elabSvmFor : CommandElab := fun stx => do
  match stx with
  | `($[$doc?:docComment]? svm_for $name:ident $binders:bracketedBinder* from $i:ident
        below $bound do $body:doSeq) =>
    let mut args : Array Term := #[]
    for binder in binders do
      for id in ← getBracketedBinderIds binder do
        args := args.push (mkIdent id)
    let call ← `($name $args* ($i + 1))
    let items ← match body with
      | `(doSeq| $items*) => pure items
      | _ => throwErrorAt body "svm_for: expected a `do` block"
    let items := items.push (← `(Lean.Parser.Term.doSeqItem| $call:term))
    elabCommand (← `(
      $[$doc?:docComment]?
      def $name $binders* ($i : UInt64) : SolanaM Unit := do
        if _h : $i < $bound then do $items*
        else pure ()
      termination_by ($bound).toNat - ($i).toNat
      decreasing_by exact LeanSVM.Loop.measure_dec ‹_›))
  | _ => throwUnsupportedSyntax

end LeanSVM.Loop
