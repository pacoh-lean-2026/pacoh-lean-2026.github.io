--- snippet Prod
#check Nat → Type
--- snippet Lam
#check (λ (x : Nat) => x + 2)
--- snippet App
#check (λ (z : String) => z ++ z) "a"
--- snippet Trivial
example (p : Prop) (h : p) : p := h
--- snippet Proof
#check And.intro
example (p : Prop) (h : p) : p ∧ p :=
  And.intro h h
--- snippet Modus Ponens
example (p q : Prop) (h : p → q) (hp : p) : q := sorry
--- snippet Have
example (p q : Prop) (hp : p) (hq : q) : (p ∧ q) ∧ (p ∧ q) :=
  have hOr := And.intro hp hq
  And.intro hOr hOr
--- end

section
--- snippet Chain 1
example (p q r : Prop) : (p → q) → (q → r) → p → r :=
  λ h₁ h₂ hp => h₂ (h₁ hp)
--- snippet Chain 2
example (p q r : Prop) : (p → q) → (q → r) → p → r :=
  λ h₁ h₂ hp =>
    show r from (h₂ ∘ h₁) hp
--- snippet And.comm
example (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  have hq : q := h.right
  show q ∧ p from And.intro hq hp
--- snippet False
example : p ∨ False → p
  | .inl hp => hp
  | .inr hf => hf.elim
--- snippet Classical
open Classical
#check em
#check absurd
--- snippet DNE
example (h: ¬¬p) : p :=
  match em p with
  | .inl hp => hp
  | .inr hnp => absurd hnp h
--- snippet DNE'
example (h: ¬¬p) : p :=
  Or.elim (em p)
    id
    (λ hnp ↦ absurd hnp h)
#check Or.elim
--- snippet Contrapositive
example (p q : Prop) : (p → q) → ¬q → ¬p :=
  λ hpq hnq hp => absurd (hpq hp) hnq
--- end

--- snippet Bool.casesOn
#eval Bool.casesOn (motive := λ _ => Nat) false 1 2
#eval Bool.casesOn (motive := λ _ => Nat) true 1 2
--- snippet Dependent type motive
#eval Bool.casesOn (motive := λ b => if b then String else Nat) false (5 : Nat) "a"
--- snippet Match Implementation
set_option pp.match false
#print f.match_1
--- snippet Triangle
def tri : Nat → Nat := Nat.rec
  (zero := 0)
  (succ := λ n prev => n + prev)
#eval tri 5
--- end

--- snippet FixedArray
inductive FixedArray (α : Type u) : Nat → Type (u + 1) where
  | nil : FixedArray α 0
  | cons : α → FixedArray α n → FixedArray α (n + 1)
--- snippet FixedArray sum
def FixedArray.sum { n : Nat } : FixedArray Nat n → Nat
  | .nil => 0
  | .cons head tail => head + tail.sum
#print FixedArray.sum
--- snippet Even-Odd List
inductive EvenOddList (α : Type u) : Bool → Type u where
  | nil : EvenOddList α true
  | cons : α → EvenOddList α isEven → EvenOddList α (not isEven)
example : EvenOddList String true :=
  .cons "a" (.cons "b" .nil)
--- snippet Invalid Recursive Parameter
inductive Bad (α : Type u) : Type (u + 2) where
  | intro
  | mult (x : Bad α) (y : Bad (List α))
--- snippet Type as Index
inductive Good : α → Type (u + 2) where
  | intro : Good α
  | mult : (x : Good α) → (y : Good (List α)) → Good α
--- end
