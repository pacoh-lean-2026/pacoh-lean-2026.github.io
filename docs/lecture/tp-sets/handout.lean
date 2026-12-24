import Mathlib

section
variable (α : Type) (s t u : Set α)

--- snippet Empty and Univ
example (x : ℕ) : x ∈ (∅ : Set ℕ) → False := id
example (x : ℕ) : x ∈ (Set.univ : Set ℕ) := trivial
--- snippet Subset-Intersection
example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u :=
  λ (x : α) (⟨hs, hu⟩: x ∈ s ∩ u) =>
    let ht: x ∈ t := h hs
    ⟨ht, hu⟩
--- snippet Subset-Intersection'
example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  intro _ -- Destructs the binder for ⊆
  rintro ⟨hs, hu⟩ -- Destructs x ∈ s ∩ u
  exact ⟨h hs, hu⟩
--- snippet Subset-Intersection''
example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  rewrite [Set.subset_def, Set.inter_def, Set.inter_def]
  rewrite [Set.subset_def] at h
  simp only [Set.mem_setOf]
  rintro x ⟨_, _⟩
  exact ⟨h x ‹x ∈ s›, ‹x ∈ u›⟩
--- snippet Inclusion-Exclusion
example : s ∩ (t ∪ u) ⊆ s ∩ t ∪ s ∩ u :=
  λ _ ⟨hs, htu⟩ => match htu with
    | .inl ht => Or.inl ⟨hs, ht⟩
    | .inr hu => Or.inr ⟨hs, hu⟩
--- snippet Inclusion-Exclusion'
example : s ∩ (t ∪ u) ⊆ s ∩ t ∪ s ∩ u := by
  rintro x ⟨_, ht | hu⟩
  case inl =>
    apply Or.inl
    exact ⟨‹x ∈ s ›, ht⟩
  case inr =>
    apply Or.inr
    exact ⟨‹x ∈ s›, hu⟩
--- snippet Reverse I-E
example : s ∩ (t ∪ u) ⊇ s ∩ t ∪ s ∩ u := sorry
--- snippet Extensionality
example : s ∩ t = t ∩ s := by
  ext x
  simp only [Set.mem_inter_iff]
  constructor <;> apply And.comm.mp
--- snippet Extensionality'
example : s ∩ t = t ∩ s := by
  ext
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩)
--- snippet Difference
example : (s \ t) \ u ⊆ s \ (t ∪ u) :=
  λ _ ⟨⟨hs, ht'⟩, hu'⟩ =>
    ⟨hs, λ htu => match htu with
      | .inl ht => absurd ht ht'
      | .inr hu => absurd hu hu'
    ⟩
--- snippet Difference'
example : (s \ t) \ u ⊆ s \ (t ∪ u) := by
  rintro x ⟨⟨hs, ht'⟩, hu'⟩
  use hs
  intro htu; cases htu <;> contradiction
--- snippet Reverse Difference
example : (s \ t) \ u ⊇ s \ (t ∪ u) := sorry
--- end
end

section
--- snippet Even and Odd
def evens : Set ℕ := { n | Even n }
def odds : Set ℕ := { n | ¬ Even n }
example : evens ∪ odds = Set.univ := by
  unfold evens odds
  ext n
  constructor
  case mp => intro; trivial
  case mpr => intro; apply Classical.em
--- snippet Indexed Union
example { α } (s : Set ℕ) (A : α → Set ℕ) : s ∩ ⋃ i, A i ⊆ ⋃ i, A i ∩ s := by
  intro x ⟨_, hai⟩
  simp only [Set.mem_iUnion] at hai ⊢
  rcases hai with ⟨i, _⟩
  exact ⟨i, ⟨‹x ∈ A i›, ‹x ∈ s›⟩⟩
--- snippet Indexed Intersection
def primes : Set ℕ := { x | Nat.Prime x }
example : (⋂ p ∈ primes, { x | ¬p ∣ x }) ⊆ { x | x = 1 } := by
  intro x
  contrapose
  simp
  apply Nat.exists_prime_and_dvd
--- snippet Euclid's Theorem
example : (⋃ p ∈ primes, { x | x ≤ p }) = univ := sorry
--- end
end

section
variable (f : α → β)
variable (s₁ s₂ : Set α)
variable (t₁ t₂ : Set β)
--- snippet Pre-Intersection
example : f ⁻¹' (t₁ ∩ t₂) = f ⁻¹' t₁ ∩ f ⁻¹' t₂ := sorry
--- snippet Pre-Image of Image
example : s₁ ⊆ f ⁻¹' (f '' s₁) :=
  λ x _ => ⟨x, ⟨‹x ∈ s₁›, rfl⟩⟩
--- snippet Image of Pre-Image
example : f '' (f ⁻¹' t₁) ⊆ t := sorry
--- end
end

section
--- snippet Z5 Setoid
def eqv (x y : ℤ) : Prop := x % 5 = y % 5
theorem is_equivalence : Equivalence eqv :=
  {
    refl := λ _ => rfl,
    symm := Eq.symm,
    trans := Eq.trans,
  }
instance eqvSetoid : Setoid ℤ where
  r := eqv
  iseqv := is_equivalence
--- snippet Z5 Quotient
def Z5 := Quotient eqvSetoid
#check (Quotient.mk eqvSetoid 12 : Z5)
--- snippet Z5 Square
def square (x : ℤ) := (x * x) % 5
theorem square_wd (x y : ℤ) : eqv x y → square x = square y := sorry
def square_z5 := Quotient.lift square square_wd
#check square_z5
#eval! square_z5 (Quotient.mk eqvSetoid 12)
--- snippet Square Totient
example (x : Z5) : (⟦square_z5 (⟦square_z5 x⟧: Z5)⟧ : Z5) = x := by
  induction x using Quotient.rec
  case f x =>
    simp [eqv, eqvSetoid, square_z5, square] at *
    sorry
  case h => rfl
--- end
end
