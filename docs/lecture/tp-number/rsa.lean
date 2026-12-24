import Mathlib

namespace Cryptography

--- snippet Definition
structure Rsa where
  p : ℕ
  q : ℕ
  e : ℕ
  hp : Nat.Prime p
  hq : Nat.Prime q
  hpq : p ≠ q
  he : e ≥ 2
  hgcd : Nat.Coprime e ((p - 1) * (q - 1))
  d : ℕ
  hd : (e * d) % ((p - 1) * (q - 1)) = 1
--- snippet Public
structure Rsa.Public where
  e : ℕ
  n : ℕ

def Rsa.public (system : Rsa) : Rsa.Public :=
  { e := system.e, n := system.p * system.q }
def Rsa.Public.encrypt (system : Rsa.Public) (m : Nat) :=
  (m ^ system.e) % system.n
def Rsa.decrypt (system : Rsa) (c : Nat) :=
  (c ^ system.d) % system.public.n
--- snippet Fermat Little Theorem
theorem fermat_little_theorem (a p : ℕ) : Nat.Prime p → ¬(p ∣ a) → a ^ (p - 1) ≡ 1 [MOD p] := by
  intros
  rewrite [← Nat.totient_prime ‹Nat.Prime p›]
  apply Nat.ModEq.pow_totient
  apply ((Nat.coprime_or_dvd_of_prime ‹Nat.Prime p› a).resolve_right ‹¬ p ∣ a›).symm
--- snippet Non-zero Lemma
lemma ne_zero_of_mod_ne_zero : a % b ≠ 0 → a ≠ 0 := by
  intro habc
  rewrite [Nat.mod_def] at habc
  rewrite [Nat.ne_zero_iff_zero_lt]
  apply Nat.zero_lt_of_lt (Nat.lt_of_sub_ne_zero habc)
--- snippet RSA Correctness
lemma rsa_correct_for_prime : Nat.Prime p →  (e * d) % (c * (p - 1)) = 1 →
  m ^ (e * d) ≡ m [MOD p] := by
  intro _ hed
  have hed₀ : e * d ≠ 0 := by
    apply ne_zero_of_mod_ne_zero
    rewrite [hed]
    decide
  by_cases hmp : m ≡ 0 [MOD p]
  · simp only [Nat.ModEq]
    rw [Nat.pow_mod, hmp, ← Nat.pow_mod, Nat.zero_pow]
    omega
  · have ⟨k, hk⟩ : ∃ h, e * d - 1 = h * (p - 1) := by
      use (c * (e * d / (c * (p - 1))))
      rewrite [Nat.mod_def, Nat.sub_eq_iff_eq_add'] at hed
      · rewrite (occs := .pos [1]) [hed, Nat.add_sub_cancel]
        ac_rfl -- Can also use ring
      · apply Nat.le_of_lt
        apply Nat.lt_of_sub_ne_zero
        rewrite [hed]
        decide
    simp only [Nat.ModEq]
    calc
      m ^ (e * d) % p = m ^ (e * d - 1 + 1) % p := by
        rw (occs := [1]) [← Nat.sub_one_add_one hed₀]
      _ = (m ^ (e * d - 1) * m) % p := by
        rw [Nat.pow_add, Nat.pow_one]
      _ = (m ^ (k * (p - 1))) * m % p := by
        rw [hk]
      _ = (m ^ (p - 1) % p) ^ k % p * (m % p) % p := by
        rw [Nat.pow_mul', Nat.mul_mod, Nat.pow_mod]
      _ = (1 % p) ^ k % p * (m % p) % p := by
        rw [fermat_little_theorem _ _ ‹p.Prime›]
        rwa [← Nat.modEq_zero_iff_dvd]
      _ = m % p := by
        rw [← Nat.pow_mod, ← Nat.mul_mod, Nat.one_pow, Nat.one_mul]
--- snippet RSA Roundtrip
theorem rsa_correct (rsa : Rsa) (m : Nat) (hm : m < rsa.public.n) :
  rsa.decrypt (rsa.public.encrypt m) = m := by
  simp only [Rsa.decrypt, Rsa.Public.encrypt, Rsa.public] at hm ⊢
  rewrite [← Nat.pow_mod, ← Nat.pow_mul]
  have hpq : rsa.p * rsa.q = Nat.lcm rsa.p rsa.q :=
    (Nat.Coprime.lcm_eq_mul ((Nat.coprime_primes rsa.hp rsa.hq).mpr rsa.hpq)).symm
  rewrite [hpq, Nat.mod_lcm (b := m)]
  · exact Nat.mod_eq_of_lt (hpq ▸ hm)
  · exact rsa_correct_for_prime rsa.hp (Nat.mul_comm (rsa.p - 1) _ ▸ rsa.hd)
  · exact rsa_correct_for_prime rsa.hq rsa.hd
--- end

end Cryptography
