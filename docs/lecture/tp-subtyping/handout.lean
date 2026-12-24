section
--- snippet Proof Reduce
theorem example_and_comm (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  have hq : q := h.right
  show q ∧ p from And.intro hq hp
variable (x : Nat)
variable (z : x ≤ 5 ∧ x > 5)
#reduce (proofs := true)  example_and_comm z
--- snippet Irrelevance
def invalid (p q: Prop) (h: p ∨ q) : String :=
  match h with
  | .inl _ => "left"
  | .inr _ => "right"
--- snippet Or.comm
example (p q : Prop) (h : p ∨ q) : q ∨ p :=
  match h with
  | .inl h' => .inr h'
  | .inr h' => .inl h'
--- snippet Subsingleton
def subsingleton (p q: Prop) (h: p ∧ q) : String :=
  match h with
  | .intro _ _ => "left and right"
--- end
end
--- snippet Reflexivity
example (x : Nat) : x + 1 = x + 1 := rfl
--- snippet Substitution
example (x y : Nat) (h : x = y) : x + 1 = y + 1 :=
  Eq.subst (motive := λ z => x + 1 = z + 1) h rfl
--- snippet Substitution'
example (x y : Nat) (h : x = y) : x + 1 = y + 1 :=
  h ▸ rfl
--- snippet Congruence
example (x y z : Nat) (h : x = y) : x + z = y + z :=
  have h1 : y + z = y + z := rfl
  have h2 := congrArg (· + z = y + z) h
  Eq.mpr h2 h1
--- snippet Congruence-Rfl
example (x y z : Nat) (h : x = y) : x + z = y + z :=
  have h2 := congrArg (· + z = y + z) h
  Eq.mpr h2 rfl
--- snippet Nat-le-mul-2
example (x : Nat) : x ≤ 2 * x :=
  have h : 1 ≤ 2 := Nat.le_of_succ_le (Nat.le_refl 2)
  have h' : 1 * x ≤ 2 * x := Nat.mul_le_mul h (Nat.le_refl x)
  have h_x1x := congrArg (· ≤ 2 * x) (Nat.one_mul x)
  Eq.mp h_x1x h'
--- end

--- snippet Incremental
example : ∀ (p q : Prop) (h : p ∨ q), q ∨ p :=
  λ p q => sorry
--- snippet Intro
theorem or_comm_1 : ∀ (p q : Prop) (h : p ∨ q), q ∨ p := by
  intro p q
  sorry
--- snippet Assumption
example (p q r : Prop) : p → q → r → q := by
  intros
  assumption
--- snippet Assumption-Quote
example (f : Nat → Nat) : f 0 ≥ f 1 → f 1 ≥ f 2 → f 0 ≥ f 2 :=
  λ (_ : f 0 ≥ f 1) (_ : f 1 ≥ f 2) =>
    show f 0 ≥ f 2 from Nat.le_trans ‹f 1 ≥ f 2› ‹f 0 ≥ f 1›
--- snippet Nat-le-mul-2'
example (x : Nat) : x ≤ 2 * x :=
  have : 1 ≤ 2 := Nat.le_of_succ_le (Nat.le_refl 2)
  have : 1 * x ≤ 2 * x := Nat.mul_le_mul ‹1 ≤ 2› (Nat.le_refl x)
  have := congrArg (· ≤ 2 * x) (Nat.one_mul x)
  Eq.mp ‹(1 * x ≤ 2 * x) = (x ≤ 2 * x)› ‹1 * x ≤ 2 * x›
--- snippet Exact
example (p : Prop) : p → p ∧ p := by
  intro hp
  exact And.intro hp hp
--- snippet Apply
example (n : Nat) : 2 * n ≤ 2 * (n + 1) := by
  apply Nat.mul_le_mul_left
  apply Nat.le_of_succ_le
  apply Nat.le_refl
--- end

--- snippet Clamp
def clamp (n : Nat) : { m : Nat // m ≤ 10 } :=
  if h : n ≤ 10 then
    ⟨n, h⟩
  else
    ⟨10, show 10 ≤ 10 from Nat.le_refl 10⟩
--- snippet Clamp'
def clamp' (n : Nat) : { m : Nat // (if n ≤ 10 then m = n else m = 10) } :=
  if _ : n ≤ 10 then
    let hp: (if n ≤ 10 then n = n else n = 10) = (n = n) := if_pos ‹n ≤ 10›
    let hi := Eq.mpr hp rfl
    ⟨n, hi⟩
  else
    let h10 := iteInduction
      (motive := id)
      (λ hp => absurd hp ‹¬ n ≤ 10›)
      (λ _ => rfl)
    ⟨10, h10⟩
--- end

--- snippet Constructor
example (n : Nat) : 0 ≤ n ∧ 0 ≤ 2 * n := by
  constructor
  apply Nat.zero_le
  apply Nat.zero_le
--- snippet Constructor'
example (n : Nat) : 0 ≤ n ∧ 0 ≤ 2 * n :=
  ⟨by apply Nat.zero_le, by apply Nat.zero_le⟩
--- snippet Cases
example (p : Prop) : ¬¬ p → p := by
  intro
  cases Classical.em p
  · assumption
  · contradiction
--- snippet Hygiene
example (p : Prop) : ¬¬ p → p := by
  intro; cases Classical.em p
  case inl h =>
    exact h
  case inr =>
    contradiction
--- snippet Induction
example (n : Nat) : n ≤ n + 1 := by
  induction n
  case zero =>
    apply Nat.zero_le
  case succ =>
    apply Nat.succ_le_succ
    assumption
--- snippet Induction'
example (n m : Nat) : n ≤ n + m := by
  induction n
  case zero =>
    apply Nat.zero_le
  case succ n h =>
    have h3 : n + (1 + m) = n + (m + 1) :=
      Nat.add_comm 1 m ▸ rfl
    have h1 : (n + m) + 1 = (n + 1) + m :=
      Nat.add_assoc n m 1 ▸ h3 ▸ (Eq.symm $ Nat.add_assoc n 1 m)
    apply Eq.subst (motive := λ z => n + 1 ≤ z) h1
    apply Nat.succ_le_succ
    exact h
--- snippet Decide
example (x : Nat) : 4 * x ≤ 10 * x := by
  apply Nat.mul_le_mul_right
  decide
--- snippet Neq
example (x : Nat) : x > 0 → x ≠ 0 := by
  intro xg xz
  suffices h : 0 > 0 from by contradiction
  exact xz ▸ xg
--- snippet Induction on negation
example (x : Nat) : x ≠ x + 1 := by
  induction x
  case zero => decide
  case succ =>
    intro hz
    have := Nat.succ_inj'.mp hz
    contradiction
--- snippet Custom motive
example (x : Nat) : x ≤ x + x :=
  Nat.recOn
    (motive := λ z => z ≤ x + z)
    x -- major
    (Nat.zero_le _ : 0 ≤ x + 0)
    λ z h => Nat.succ_le_succ ‹z ≤ x + z›
--- snippet Induction motive
example (x : Nat) : x ≤ x + x := by
  suffices h : ∀ y, y ≤ x + y by exact h x
  intro y; induction y
  case zero => apply Nat.zero_le
  case succ y h =>
    apply Eq.subst (Nat.add_assoc x y 1)
    exact Nat.succ_le_succ h
--- snippet Strong Induction
example (x : Nat) : x ≤ x + x := by
  induction x using Nat.strongRecOn
  sorry
--- end
