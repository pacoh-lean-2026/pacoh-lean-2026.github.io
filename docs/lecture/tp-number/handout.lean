import Mathlib

--- snippet GCD
#check Nat.gcd
#eval Nat.gcd 12 16
--- snippet Nat.Coprime
#print Nat.Coprime
example : Nat.Coprime 12 7 := by norm_num
--- snippet Primes
#check Nat.prime_def_lt
#check Nat.Prime.eq_one_or_self_of_dvd
--- snippet Prime-Decidable
example : Nat.Prime 17 := by decide
example : Nat.Prime 65537 := by norm_num
example : Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 :=
  ⟨Nat.prime_two, ⟨Nat.prime_three, Nat.prime_five⟩⟩
--- snippet Divide into square
#check Nat.Prime.dvd_mul
theorem divide_into_square (p n : ℕ) : Nat.Prime p → p ∣ n^2 → p ∣ n := by
  intro _ hn2
  rw [Nat.pow_two] at hn2
  have := (Nat.Prime.dvd_mul ‹Nat.Prime p›).mp hn2
  cases this <;> assumption
--- snippet Irrational
theorem coprime_square_fact_2 (p q : ℕ) : p.Coprime q → p^2 ≠ 2 * q^2 := by
  contrapose
  intro h_eq
  rewrite [Classical.not_not] at h_eq
  have : 2 ∣ p^2 := by
    apply dvd_iff_exists_eq_mul_right.mpr
    exact ⟨q^2, h_eq⟩
  have : 2 ∣ p := divide_into_square 2 p Nat.prime_two ‹2 ∣ p^2›
  obtain ⟨k, he⟩ := dvd_iff_exists_eq_mul_right.mp this
  have : 2*2*k^2 = 2*q^2:= by
    calc
      2*2 * k^2 = (2*k)^2 := by ring
      _ = 2*q^2 := by rw [←he, h_eq]
  have : 2*k^2 = q^2 := by
    rw [←Nat.mul_right_inj (by decide : 2 ≠ 0), ←Nat.mul_assoc 2 2 (k^2)]
    exact this
  have : 2 ∣ q^2 := by
    apply dvd_iff_exists_eq_mul_right.mpr
    exact ⟨k^2, Eq.symm this⟩
  have : 2 ∣ q := divide_into_square 2 q Nat.prime_two ‹2 ∣ q^2›
  have : 2 ∣ p.gcd q := Nat.dvd_gcd ‹2 ∣ p› ‹2 ∣ q›
  intro h_coprime
  rw [h_coprime] at this
  contradiction
--- snippet Prime Factors
#check Nat.primeFactors
#check Nat.primeFactorsList
#check Nat.prime_of_mem_primeFactorsList
#check Nat.prod_primeFactorsList
#check Nat.primeFactorsList_unique
#eval (72 : Nat).primeFactorsList
--- snippet Nat.factorization
#check Nat.factorization
#check Nat.factorization_pow
#check Nat.factorization_mul
#eval (72 : Nat).factorization
--- snippet Square of Prime
lemma even_diff_one { a b : ℕ } : ¬ 2 * a = 2 * b + 1 := sorry
example { m n p : ℕ } { nz : n ≠ 0 } : p.Prime → m^2 ≠ p*n^2 := by
  intro _ h_eq
  have : n^2 ≠ 0 := by simpa
  have : p ≠ 0 := Nat.Prime.ne_zero ‹p.Prime›
  have h1 : (m^2).factorization p = 2 * m.factorization p := by
    rw [Nat.factorization_pow]; rfl
  have h2 : (p*n^2).factorization p = 2 * n.factorization p + 1 := by
    rw [Nat.factorization_mul ‹p ≠ 0› ‹n^2 ≠ 0›, Nat.factorization_pow]
    simp
    rw [Nat.Prime.factorization ‹p.Prime›]
    simp
    ring
  have : 2 * m.factorization p = 2 * n.factorization p + 1 := by
    rw [← h1, h_eq, h2]
  exact even_diff_one this
--- snippet Congruence
example : 5 ≡ 18 [MOD 13] := by decide
example : 5 ≡ -1 [ZMOD -3] := by decide
--- snippet Congruence-Power
example (a b n : ℤ) (p : ℕ) : a ≡ b [ZMOD n] → a^p ≡ b^p [ZMOD n] := by
  intro hcong
  induction p
  repeat rw [Int.pow_zero]
  repeat rw [Int.pow_succ]
  apply Int.ModEq.mul <;> assumption
--- snippet Z17 Inverse
#eval (5 : ZMod 17) * (24 : ZMod 17)
--- end
