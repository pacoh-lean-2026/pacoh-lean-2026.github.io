import Lean
open Lean

section
--- snippet Unification Example
#eval do
  let e1 ← Elab.Term.elabTerm (← `(term|List Nat)) .none
  let e2 ← Elab.Term.elabTerm (← `(term|List _)) .none
  logInfo m!"{← Meta.ppExpr e1}"
  logInfo m!"{← Meta.ppExpr e2}"
  let flag ← Meta.isDefEq e1 e2
  logInfo m!"After {flag}, e2 := {← Meta.ppExpr e2}"
--- snippet MCtx Depth
#eval do
  let e1 ← Elab.Term.elabTerm (← `(term|List Nat)) .none
  let e2 ← Elab.Term.elabTerm (← `(term|List _)) .none
  let flag ← Meta.withNewMCtxDepth do Meta.isDefEq e1 e2
  logInfo m!"After {flag}, e2 := {← Meta.ppExpr e2}"
--- snippet Tracing Unification
set_option trace.Meta.isDefEq true in
#check true || false
--- snippet Tracing Unification Meta
#eval do
  let e1 ← Elab.Term.elabTerm (← `(term|List Nat)) .none
  let e2 ← Elab.Term.elabTerm (← `(term|List _)) .none
  let flag ←
    withOptions (·.setBool `trace.Meta.isDefEq true) do
    Meta.withNewMCtxDepth do Meta.isDefEq e1 e2
  logInfo m!"After {flag}, e2 := {← Meta.ppExpr e2}"
--- snippet withoutModifyingState
#eval show Elab.Term.TermElabM _ from do
  let e1 ← Elab.Term.elabTerm (← `(term|20 + 5)) .none
  let e2 ← Elab.Term.elabTerm (← `(term|_ + 5)) .none
  withoutModifyingState do
    let flag ← Meta.isDefEq e1 e2
    -- dont rollback the logs
    IO.println s!"Inner ({flag}): e2 := {← Meta.ppExpr e2}"
  logInfo m!"Outer: e2 := {← Meta.ppExpr e2}"
end

section
--- snippet isDefEqStringLit
#eval do
  let string ← Elab.Term.elabTerm (← `(term|String)) (.some $ .sort 0)
  let e1 ← Elab.Term.elabTerm (← `(term|"hi")) (.some string)
  let e2 ← Elab.Term.elabTerm (← `(term|String.mk ['h', 'i'])) (.some string)
  let flag ← Meta.isDefEqStringLit e1 e2
  logInfo m!"After unification ({flag}): e2 := {← Meta.ppExpr e2}"
--- snippet isDefEqEta
#eval do
  let e1 ← Elab.Term.elabTerm (← `(term|Nat.succ)) .none
  let e2 ← Elab.Term.elabTerm (← `(term|λ (x : Nat) => _)) .none
  let flag ← Meta.isDefEq e1 e2
  logInfo m!"After unification ({flag}): e2 := {← Meta.ppExpr e2}"
--- snippet isDefEqEtaStruct
structure Point where
  x : Nat
  y : Nat
#eval do
  let e1 ← Elab.Term.elabTerm (← `(term|sorry)) .none
  let e2 ← Elab.Term.elabTerm (← `(term|Point.mk _ _)) .none
  let flag ←
    withOptions (·.setBool `trace.Meta.isDefEq.eta.struct true) do
    Meta.isDefEq e1 e2
  logInfo m!"After unification ({flag}): e2 := {← Meta.ppExpr e2}"
--- snippet isDefEqDelta
def mystery x := x + 1
#eval do
  let e1 ← Elab.Term.elabTerm (← `(term|Nat.add 5 1)) .none
  let e2 ← Elab.Term.elabTerm (← `(term|mystery 5)) .none
  let flag ←
    withOptions (·.setBool `trace.Meta.isDefEq.delta true) do
    Meta.isDefEq e1 e2
  logInfo m!"After unification ({flag}): e2 := {← Meta.ppExpr e2}"
--- snippet Check config
#eval do
  let config ← Meta.getConfig
  logInfo m!"foApprox := {config.foApprox}"
  logInfo m!"ctxApprox := {config.ctxApprox}"
  logInfo m!"constApprox := {config.constApprox}"
--- snippet foApprox
#eval do
  let t ← Elab.Term.elabTerm (← `(term|Nat → Nat → Nat)) .none
  let f ← Meta.mkFreshExprMVar t
  Meta.withLocalDecl `f .default f λ _f => do
  let e1 ← Elab.Term.elabTerm (← `(term|Nat.add 5 10)) .none
  let e2 := mkApp2 f (.lit (.natVal 5)) (.lit (.natVal 10))
  let flag ←
    Meta.withConfig ({ · with foApprox := false, ctxApprox := false, constApprox := false}) $
    Meta.isDefEq e1 e2
  logInfo m!"After unification ({flag}): e2 := {← Meta.ppExpr e2}"
--- end
end
