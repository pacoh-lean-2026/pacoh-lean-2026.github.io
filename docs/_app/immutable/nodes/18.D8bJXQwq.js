import{a,f as n,t as y}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as ie,f as d,a as se,c as N,s as t,r as g,n as h}from"../chunks/1v7Msf3L.js";import{b as de}from"../chunks/CcTWKgcm.js";import{i as pe}from"../chunks/Da_Oyc2e.js";import{S as i,C as b,N as $}from"../chunks/Dhrx1ILH.js";import{d as W,C as p}from"../chunks/CoEJ802k.js";const ce=`import Mathlib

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
`,_e=`import Mathlib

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
`;var me=n("<h2>Divisors</h2>"),le=n(`There are fast gcd algorithms used for Lean's <code>Nat.gcd</code> function, but they are substituted in at compile time via <code>@[extern "lean_nat_gcd"]</code>.`,1),he=n("<h3>The GCD Function</h3> <!> <!> <!>",1),ue=n("<code>norm_num</code> is a much faster tactic than <code>decide</code> when it comes to coprimes and primality testing.",1),ve=n("<h3>Coprime</h3> <!> <!> <!>",1),fe=n("<h3>Primes</h3> <p>There are two definitions of prime numbers</p> <!>",1),$e=n(`Using <code>decide</code> will use <code>Nat.prime_def_lt</code> to
         test primality, which is slow!`,1),ye=n("<h3>Primes</h3> <p>Primality is decidable by virtue of <code>Nat.prime_def_lt</code></p> <!> <!>",1),Ne=n(`If you leave out the name in a <code>have</code> statement, it is given
         the name <code>this</code> and can be used immediately.`,1),ge=n("<h3>Example: Divide into Square</h3> <!> <!>",1),be=n("<h3>Example: Irrationality of 2</h3> <!>",1),Pe=n("<h2>Factorization</h2>"),qe=n("<h3><code>Nat.factorization</code></h3> <p><code>Nat.factorization</code> is a <b>finitely-supported function</b></p> <!>",1),we=n("<code>Finsupp α M</code> can also be written as <code>α →₀ M</code>.",1),ke=n("<h3>Finitely Supported Functions</h3> <p>A function has a finite support when its zero outside of some <code>Finset</code></p> <!> <!>",1),ze=n("<h3>Square of Prime</h3> <!>",1),xe=n("<h2>Modular Arithmetic</h2>"),Ce=n(`<code>n.ModEq a b</code> can also be written as <code>a ≡ b [MOD
         n]</code>, with the abbreviation <code>\\==</code> for <code>≡</code>.`,1),Me=n("<h3>Modular Equality</h3> <!> <!>",1),Re=n("<h3>Congruence</h3> <!>",1),Fe=n("<h3>Congruence-Power</h3> <!>",1),De=n("<h3>$\\Int/p\\Int$</h3> <!>",1),Se=n("<h3>Decidability in $\\Int/p\\Int$</h3> <!>",1),Ie=n("<h2>RSA Encryption</h2>"),X=n("<h3>Settings</h3> <!>",1),Ee=n("<h3>Fermat's Little Theorem</h3> <!>",1),Te=n("<h3>Non-zero Lemma</h3> <!>",1),Le=n('<h3>RSA Correctness</h3> <!> <aside class="notes"><code>ac_rfl</code> proves equalities up to application of an associative and commutative operator.</aside>',1),Ae=n("<h3>RSA Roundtrip</h3> <!>",1),Ze=n('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!></section>',1);function Je(Y,z){ie(z,!1);const x="Proof Montage: Number Theory",u=W(ce),f=W(_e);var ee={lectureTitle:x};pe();var C=Ze(),P=d(C),te=N(P);te.textContent="Proof Montage: Number Theory",g(P);var q=t(P,2),M=N(q);i(M,{children:(r,s)=>{var e=me();a(r,e)},$$slots:{default:!0}});var R=t(M,2);i(R,{children:(r,s)=>{var e=he(),o=t(d(e),2);p(o,{get code(){return u},key:"GCD",lines:!0});var m=t(o,2);b(m,{category:"message",lines:!0,children:(l,_)=>{h();var v=y(`Nat.gcd (m n : ℕ) : ℕ
4`);a(l,v)},$$slots:{default:!0}});var c=t(m,2);$(c,{category:"program",children:(l,_)=>{h();var v=le();h(4),a(l,v)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var F=t(R,2);i(F,{children:(r,s)=>{var e=ve(),o=t(d(e),2);p(o,{get code(){return u},key:"Nat.Coprime"});var m=t(o,2);b(m,{category:"message",children:(l,_)=>{h();var v=y();v.nodeValue=`
@[reducible] def Nat.Coprime : ℕ → ℕ → Prop :=
  fun m n => m.gcd n = 1
`,a(l,v)},$$slots:{default:!0}});var c=t(m,2);$(c,{category:"math",children:(l,_)=>{var v=ue();h(3),a(l,v)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var D=t(F,2);i(D,{animate:!0,children:(r,s)=>{var e=fe(),o=t(d(e),4);p(o,{get code(){return u},key:"Primes"}),a(r,e)},$$slots:{default:!0}});var S=t(D,2);i(S,{animate:!0,children:(r,s)=>{var e=ye(),o=t(d(e),4);p(o,{get code(){return u},key:"Prime-Decidable"});var m=t(o,2);$(m,{category:"program",children:(c,l)=>{h();var _=$e();h(4),a(c,_)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var I=t(S,2);i(I,{children:(r,s)=>{var e=ge(),o=t(d(e),2);p(o,{get code(){return u},key:"Divide into square"});var m=t(o,2);$(m,{category:"math",children:(c,l)=>{h();var _=Ne();h(4),a(c,_)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var re=t(I,2);i(re,{children:(r,s)=>{var e=be(),o=t(d(e),2);p(o,{get code(){return u},key:"Irrational",lines:"1-4|5-9|10-13|14-19|20-24"}),a(r,e)},$$slots:{default:!0}}),g(q);var w=t(q,2),E=N(w);i(E,{children:(r,s)=>{var e=Pe();a(r,e)},$$slots:{default:!0}});var T=t(E,2);i(T,{children:(r,s)=>{var e=qe(),o=t(d(e),4);p(o,{get code(){return u},key:"Nat.factorization"}),a(r,e)},$$slots:{default:!0}});var L=t(T,2);i(L,{children:(r,s)=>{var e=ke(),o=t(d(e),4);b(o,{category:"ref",children:(c,l)=>{h();var _=y();_.nodeValue=`
structure Finsupp (α : Type*) (M : Type*) [Zero M] where
  support : Finset α
  toFun : α → M
  mem_support_toFun : ∀ a, a ∈ support ↔ toFun a ≠ 0
`,a(c,_)},$$slots:{default:!0}});var m=t(o,2);$(m,{category:"math",children:(c,l)=>{var _=we();h(3),a(c,_)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var oe=t(L,2);i(oe,{children:(r,s)=>{var e=ze(),o=t(d(e),2);p(o,{get code(){return u},key:"Square of Prime",lines:"1|2-5|6-13|14-16"}),a(r,e)},$$slots:{default:!0}}),g(w);var k=t(w,2),A=N(k);i(A,{children:(r,s)=>{var e=xe();a(r,e)},$$slots:{default:!0}});var Z=t(A,2);i(Z,{children:(r,s)=>{var e=Me(),o=t(d(e),2);b(o,{category:"ref",children:(c,l)=>{h();var _=y(`def Nat.ModEq (n a b : ℕ) :=
  a % n = b % n
def Int.ModEq (n a b : ℤ) :=
  a % n = b % n`);a(c,_)},$$slots:{default:!0}});var m=t(o,2);$(m,{category:"math",children:(c,l)=>{var _=Ce();h(7),a(c,_)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var O=t(Z,2);i(O,{children:(r,s)=>{var e=Re(),o=t(d(e),2);p(o,{get code(){return u},key:"Congruence"}),a(r,e)},$$slots:{default:!0}});var G=t(O,2);i(G,{children:(r,s)=>{var e=Fe(),o=t(d(e),2);p(o,{get code(){return u},key:"Congruence-Power"}),a(r,e)},$$slots:{default:!0}});var V=t(G,2);i(V,{children:(r,s)=>{var e=De(),o=t(d(e),2);b(o,{category:"ref",children:(m,c)=>{h();var l=y(`def ZMod : ℕ → Type
  | 0 => ℤ
  | n + 1 => Fin (n + 1)`);a(m,l)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var ae=t(V,2);i(ae,{children:(r,s)=>{var e=Se(),o=t(d(e),2);p(o,{get code(){return u},key:"Z17 Inverse"}),a(r,e)},$$slots:{default:!0}}),g(k);var j=t(k,2),U=N(j);i(U,{children:(r,s)=>{var e=Ie();a(r,e)},$$slots:{default:!0}});var B=t(U,2);i(B,{animate:!0,children:(r,s)=>{var e=X(),o=t(d(e),2);p(o,{get code(){return f},key:"Definition",lines:!0}),a(r,e)},$$slots:{default:!0}});var H=t(B,2);i(H,{animate:!0,children:(r,s)=>{var e=X(),o=t(d(e),2);p(o,{get code(){return f},key:"Public"}),a(r,e)},$$slots:{default:!0}});var J=t(H,2);i(J,{children:(r,s)=>{var e=Ee(),o=t(d(e),2);p(o,{get code(){return f},key:"Fermat Little Theorem"}),a(r,e)},$$slots:{default:!0}});var K=t(J,2);i(K,{children:(r,s)=>{var e=Te(),o=t(d(e),2);p(o,{get code(){return f},key:"Non-zero Lemma"}),a(r,e)},$$slots:{default:!0}});var Q=t(K,2);i(Q,{children:(r,s)=>{var e=Le(),o=t(d(e),2);p(o,{get code(){return f},key:"RSA Correctness",lines:"1-7|8-11|12-21|22-35"}),h(2),a(r,e)},$$slots:{default:!0}});var ne=t(Q,2);return i(ne,{children:(r,s)=>{var e=Ae(),o=t(d(e),2);p(o,{get code(){return f},key:"RSA Roundtrip",lines:"1-4|5-10"}),a(r,e)},$$slots:{default:!0}}),g(j),a(Y,C),de(z,"lectureTitle",x),se(ee)}export{Je as component};
