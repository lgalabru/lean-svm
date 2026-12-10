/-
  Examples.ConstLoop
  Regression for `svm_const` and `svm_for`: a program whose sizes come from `Nat` definitions and
  whose loops are written with `svm_for` must compile and pass `--certify`.

  The program writes `i * 3` into byte `i` of its account for `i < FILL_LEN`, then XORs the first
  `PAIRS` bytes pairwise into the second half, using a loop whose bound is a parameter.
-/
import LeanSVM

open LeanSVM

namespace Examples.ConstLoop

/-- A size as a specification would state it: a list computation the compiler cannot lower. -/
def sizes : List Nat := [8, 8, 16]
def FILL : Nat := sizes.sum

svm_const FILL_LEN := FILL
svm_const PAIRS := FILL / 2

example : FILL_LEN = 32 := rfl
example : PAIRS.toNat = FILL / 2 := PAIRS.toNat_eq

svm_for fill (data : Ptr) from i below FILL_LEN do
  storeU8 data i (i * 3).toUInt8

svm_for mix (data : Ptr) (count : UInt64) from i below count do
  let a ← loadU8 data i
  let b ← loadU8 data (i + count)
  storeU8 data (i + count) (a ^^^ b)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen account) >= FILL_LEN) Err.invalidAccountData
  let data := AccountView.dataPtr account
  fill data 0
  mix data PAIRS 0

section Checks
open Lean Elab Command in
run_cmd do
  match LeanSVM.Compiler.compileEntrypointCertified (← getEnv) ``entrypoint with
  | .error e => throwError s!"REGRESSION: svm_const/svm_for program failed --certify: {e}"
  | .ok cert =>
    unless cert.lowerValid && cert.optValid && cert.refinementValid do
      throwError "REGRESSION: svm_const/svm_for program is not fully certified"
end Checks

end Examples.ConstLoop
