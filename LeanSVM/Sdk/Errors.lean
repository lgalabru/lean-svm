/-
  LeanSVM.Sdk.Errors
  `svm_errors`: a program's custom errors, as an enum with fixed codes.

      svm_errors SlhDsaError where
        | invalidSignature = 1
        | writeOutOfBounds = 2

  declares the inductive `SlhDsaError`, `SlhDsaError.code : SlhDsaError → UInt32`,
  `SlhDsaError.err : SlhDsaError → UInt64` (the value `SolanaM.fail` and `SolanaM.require`
  take, via `Err.custom`), and `SlhDsaError.codes : List (String × UInt32)` for clients and IDLs.
  The codes are part of the program's interface, so each is written down rather than derived from
  the order of the constructors; the command refuses duplicates and zero (which `Err.custom`
  reserves).
-/
import Lean
import LeanSVM.Types

namespace LeanSVM.Errors

open Lean Elab Command

declare_syntax_cat svmErrorArm
syntax (docComment)? "| " ident " = " num : svmErrorArm

/-- Declare a program's custom errors with fixed codes. -/
syntax (name := svmErrors) (docComment)? "svm_errors " ident " where" (colGt svmErrorArm)+ : command

private structure Arm where
  doc? : Option (TSyntax `Lean.Parser.Command.docComment)
  name : Ident
  code : TSyntax `num

private def parseArm (arm : Syntax) : CommandElabM Arm := do
  match arm with
  | `(svmErrorArm| $[$doc?:docComment]? | $name:ident = $code:num) => pure { doc?, name, code }
  | _ => throwUnsupportedSyntax

private def checkCodes (arms : Array Arm) : CommandElabM Unit := do
  let mut seen : Array Nat := #[]
  for arm in arms do
    let code := arm.code.getNat
    if code == 0 then
      throwErrorAt arm.code "svm_errors: code 0 is reserved (Err.custom 0 is not a custom error)"
    if code ≥ 2 ^ 32 then
      throwErrorAt arm.code "svm_errors: {code} does not fit in UInt32"
    if seen.contains code then
      throwErrorAt arm.code "svm_errors: code {code} is used twice"
    seen := seen.push code

@[command_elab svmErrors] def elabSvmErrors : CommandElab := fun stx => do
  match stx with
  | `($[$doc?:docComment]? svm_errors $type:ident where $arms:svmErrorArm*) =>
    let arms ← arms.mapM (fun arm => parseArm arm.raw)
    checkCodes arms
    let ctors ← arms.mapM fun arm =>
      `(Lean.Parser.Command.ctor| $[$arm.doc?:docComment]? | $arm.name:ident)
    elabCommand (← `($[$doc?:docComment]? inductive $type where $ctors:ctor* deriving DecidableEq, Repr))
    let codeName := mkIdentFrom type (type.getId ++ `code)
    let errName := mkIdentFrom type (type.getId ++ `err)
    let codesName := mkIdentFrom type (type.getId ++ `codes)
    let codeAlts ← arms.mapM fun arm =>
      `(Lean.Parser.Term.matchAltExpr| | .$arm.name:ident => $arm.code)
    elabCommand (← `(
      /-- The error's code, as clients see it in `Custom(code)`. -/
      @[inline] def $codeName : $type → UInt32 $codeAlts:matchAlt*))
    elabCommand (← `(
      /-- The error as an instruction result, for `SolanaM.fail` and `SolanaM.require`. -/
      @[inline] def $errName (e : $type) : UInt64 := LeanSVM.Err.custom ($codeName e)))
    let entries ← arms.mapM fun arm =>
      `(($(quote arm.name.getId.toString), ($arm.code : UInt32)))
    elabCommand (← `(
      /-- Every error's name and code, in declaration order. -/
      def $codesName : List (String × UInt32) := [$entries,*]))
  | _ => throwUnsupportedSyntax

end LeanSVM.Errors
