import Lean
open Lean

namespace Sandbox
--- snippet Red-Green-Blue
syntax (name := xxx) "red" : command
syntax (name := yyy) "green" : command
syntax (name := zzz) "blue" : command

@[macro xxx] def redMacro : Macro := λ stx =>
  match stx with
  | _ => `(green)

@[macro yyy] def greenMacro : Macro := λ stx =>
  match stx with
  | _ => `(blue)

@[command_elab zzz] def blueElab : Elab.Command.CommandElab := λ _stx =>
  logInfo "finally, blue!"

red -- finally, blue!
--- end
end Sandbox

section
--- snippet Infix
infixl:50 " %% " => λ x y => Nat.gcd x y
#eval 12 %% 8
--- snippet Precedence
#eval 12 + 5 %% 8
--- snippet Notation
notation:65 lhs:65 " ~ " rhs:65 => (if lhs > rhs then lhs - rhs else rhs - lhs)
#eval 9 ~ 5 ~ 4
#eval 9 ~ (5 ~ 4)
#eval (9 ~ 5) ~ 4
--- snippet Syntax
syntax "hi" : term
#check_failure hi
--- snippet Syntax Tree
namespace Colours
scoped syntax "Red" : term
scoped syntax "Green" : term
scoped syntax "Blue" : term
scoped syntax:40 term " multiply " term : term
scoped syntax:41 term " blend " term : term
#check_failure Red multiply Green
end Colours
--- snippet Syntax Category
declare_syntax_cat colour
syntax "Red" : colour
syntax "Green" : colour
syntax "Blue" : colour
syntax:40 colour " multiply " colour : colour
syntax:41 colour " blend " colour : colour
syntax "[Colour|" colour "]" : term
#check_failure [Colour|Red multiply Green]
--- snippet Lighter and Darker
syntax lighter := "lighter"
syntax darker := "darker"
--- snippet Syntax Combinators
syntax modifier := lighter <|> darker
syntax modifiers := modifier,+
syntax:41 colour modifiers : colour
#check_failure [Colour|Blue lighter darker lighter]
--- end
end

section
--- snippet Macro on Syntax
syntax:10 (name := duplicate) "DUPLICATE " term:11 : term

@[macro duplicate] def duplicateImpl: Macro
  | `(DUPLICATE $t:term) => `( ($t, $t) )
  | _ => Macro.throwUnsupported
#eval DUPLICATE 5
--- snippet macro_rules
syntax:10 (name := triplicate) "TRIPLICATE " term:11 : term

macro_rules
  | `(TRIPLICATE $t:term) => `( ($t, $t, $t) )
#eval TRIPLICATE 5
--- end
end

section
--- snippet Command
syntax (name := mystery1) "#mystery1" : command
@[command_elab mystery1]
def mystery1Impl : Elab.Command.CommandElab := fun stx => do
  logInfo "Hi (from mystery 1)"
#mystery1
--- snippet Elab Command
elab "#mystery2" : command =>
  logInfo "Hi (from mystery 2)"
#mystery2
--- snippet Singleton
syntax (name := singletonTerm) "singleton " term : term
@[term_elab singletonTerm]
def singletonTermImpl : Elab.Term.TermElab := fun stx _type? => do
  let inner ← Elab.Term.elabTerm stx[1] .none
  Meta.mkAppM ``List.singleton #[inner]
#eval singleton 5
--- snippet Postponing
#check set_option trace.Elab.postpone true in List.foldr .add 0 [1,2,3]
--- end
end

-- tactics
section
open Elab Tactic
--- snippet tactic macro
syntax "rep" tactic : tactic

macro_rules
  | `(tactic|rep $t) =>
  `(tactic|
    first
      | $t; rep $t
      | skip)

example : 0 ≤ 4 := by
  rep (apply Nat.le.step)
  apply Nat.le.refl
--- snippet reverse
syntax (name := reverse) "reverse" : tactic

@[tactic reverse] def evalReverse : Tactic := fun _ => do
  let goals ← Tactic.getUnsolvedGoals
  Tactic.setGoals goals.reverse

example : p ∧ q ∧ r := by
  constructor -- goals: p, q ∧ r
  reverse     -- goals: q ∧ r, p
  constructor -- goals: q, r, p
  reverse     -- goals: p, r, q
  all_goals sorry
--- snippet contra
syntax (name := contra) "contra" : tactic

@[tactic contra] def evalContra : Tactic := fun _ => Tactic.withMainContext do
  let decls ← getMainDecl
  let fvs := decls.lctx.getFVars
  for fv in fvs do
    let t ← Meta.inferType fv
    let tt ← Meta.inferType t
    if tt.isProp then
      for fv' in fvs do
        let t' ← Meta.inferType fv'
        let tt' ← Meta.inferType t'
        if tt'.isProp then
          if t' == .app (.const ``Not []) t then
            let mv ← getMainGoal
            let u ← Meta.getLevel (← getMainTarget)
            mv.assign (mkApp4 (.const ``absurd [u]) t (← mv.getType) fv fv')
            return
  throwError m!"Could not find a prop and its negation"

example : p → ¬p → r := by
  intros
  contra

example : p → q → r := by
  intros
  contra
--- end
end
