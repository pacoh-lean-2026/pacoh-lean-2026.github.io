import Lean

--- snippet Delaboration
#check λ (x : Nat) => @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x 1
--- end

open Lean
--- snippet Or.comm
#eval show CoreM _ from do
  let env ← MonadEnv.getEnv
  let .some c := env.find? `Or.comm | unreachable!
  IO.println c.type
--- snippet Tautology
#eval Expr.lam `p (.sort 0) (.lam `h (.bvar 0) (.bvar 0) .default) .default
--- snippet Nat
#eval Expr.const `Nat []
--- snippet Nat.zero
open Nat in
#eval Expr.const ``zero []
#eval Expr.const `zero []
--- snippet 1 + 2
#eval mkApp2 (.const `Nat.add []) (.lit (.natVal 1)) (.lit (.natVal 2))
--- snippet Beta reduce
#eval (Expr.lam `p (.sort 0) (.lam `h (.bvar 0) (.bvar 0) .default) .default).beta #[.const `False []]
--- end

--- snippet Or.comm pretty-print
#eval do
  let env ← MonadEnv.getEnv
  let .some c := env.find? `Or.comm | unreachable!
  IO.println s!"{← Meta.ppExpr c.type}"
--- snippet Type Checking
#eval do
  let e1 : Expr := .lam `p (.sort 0) (.lam `h (.bvar 0) (.bvar 0) .default) .default
  Meta.check e1
  Meta.checkWithKernel e1
  let t ← Meta.inferType e1
  IO.println s!"Type is {← Meta.ppExpr t}"
--- snippet Type Checking Failure
#eval do
  let e1 : Expr := .lam `p (.const `Nat []) (.lam `h (.bvar 0) (.bvar 0) .default) .default
  IO.println s!"This invalid expr is {← Meta.ppExpr e1}"
  Meta.check e1
--- snippet mkFreshExprMVar
#eval do
  let n ← Meta.mkFreshExprMVar (Expr.const `Nat [])
  let v ← getExprMVarAssignment? n.mvarId!
  IO.println s!"n[1] := {v}"
  n.mvarId!.assign (.const `Nat.zero [])
  let v ← getExprMVarAssignment? n.mvarId!
  IO.println s!"n[2] := {v}"
--- snippet instantiateMVars
#eval do
  let n ← Meta.mkFreshExprMVar (Expr.const `Nat [])
  n.mvarId!.assign (.const `Nat.zero [])
  let v ← instantiateMVars n
  IO.println s!"n[2] := {← Meta.ppExpr v}"
--- snippet LocalContext
#eval show MetaM _ from do
  Meta.withLocalDecl `x .default (.const `Nat []) λ x => do
    let t ← x.fvarId!.getType
    IO.println s!"x : {← Meta.ppExpr t}"
--- snippet Tautology Proof
#eval do
  let root ← Meta.mkFreshExprMVar $ Expr.forallE `p (.sort 0) (.forallE `h (.bvar 0) (.bvar 1) .default) .default
  IO.println s!"root [1] := {← Meta.ppExpr $ ← instantiateMVars root}"
  let (_p, g2) ← root.mvarId!.intro1
  IO.println s!"root [2] := {← Meta.ppExpr $ ← instantiateMVars root}"
  let (h, g3) ← g2.intro1
  g3.assign (.fvar h)
  IO.println s!"root [3] := {← Meta.ppExpr $ ← instantiateMVars root}"
--- snippet withContext
#eval do
  let root ← Meta.mkFreshExprMVar $ Expr.forallE `p (.sort 0) (.forallE `h (.bvar 0) (.bvar 1) .default) .default
  let (p, g2) ← root.mvarId!.intro1
  let (h, g3) ← g2.intro1
  g3.withContext do
    IO.println s!"p : {← Meta.ppExpr $ ← p.getType}"
    IO.println s!"h : {← Meta.ppExpr $ ← h.getType}"
--- snippet Reduce
#eval Meta.reduce $ mkApp2 (.const `Nat.add []) (.lit (.natVal 1)) (.lit (.natVal 2))
--- snippet Weak-Head Reduce
#eval Meta.whnf $ mkApp2 (.const `Nat.add []) (.lit (.natVal 1)) (.lit (.natVal 2))
--- end

--- snippet Parsing
def parseTerm (s : String) : CoreM Syntax := do
  let .ok stx := Parser.runParserCategory
    (env := ← MonadEnv.getEnv)
    (catName := `term)
    (input := s)
    (fileName := ← getFileName) | unreachable!
  return stx
#eval show CoreM _ from do
  let code := "fun (x : Nat) => x + 1"
  let stx ← parseTerm code
  IO.println s!"{stx}"
--- snippet Elaborating
#eval show Elab.TermElabM _ from do
  let stx ← parseTerm "fun (x : Nat) => x + 1"
  let t ← Elab.Term.elabTerm (stx := stx) .none
  IO.println s!"{← Meta.ppExpr t}"
--- snippet forallTelescope
#eval show Elab.TermElabM _ from do
  let stx ← parseTerm "forall (x : Nat), Nat"
  let t ← Elab.Term.elabTerm (stx := stx) .none
  Meta.forallTelescope t λ args target => do
    let #[x] := args | unreachable!
    IO.println s!"x : {← Meta.ppExpr $ ← Meta.inferType x}"
    IO.println s!"⊢ {← Meta.ppExpr target}"
--- snippet Or.comm proof
#eval show Elab.TermElabM _ from do
  let stx ← parseTerm "forall (p q : Prop), Or p q → Or q p"
  let t ← Elab.Term.elabTerm (stx := stx) (expectedType? := .some $ .sort 0)
  Meta.forallTelescope t λ args target => do
    let #[p, q, h] := args | unreachable!
    let root ← Meta.mkFreshExprMVar target
    let #[gl, gr] ← root.mvarId!.cases h.fvarId! | unreachable!
    let [gl'] ← gl.mvarId.apply (.const `Or.inr []) | unreachable!
    gl'.assign gl.fields[0]!
    let [gr'] ← gr.mvarId.apply (.const `Or.inl []) | unreachable!
    gr'.assign gr.fields[0]!
    let root ← instantiateMVars root
    Meta.check root
    IO.println s!"x : {← Meta.ppExpr root}"
--- end
