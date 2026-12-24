import{a as t,f as a,t as te}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as ae,f as u,a as ie,c as m,s as n,r as c,n as _}from"../chunks/1v7Msf3L.js";import{b as se}from"../chunks/CcTWKgcm.js";import{i as ue}from"../chunks/Da_Oyc2e.js";import{S as i,N as le,C as pe}from"../chunks/Dhrx1ILH.js";import{d as D,C as l}from"../chunks/CoEJ802k.js";const de=`import Mathlib

--- snippet Group examples
example {G : Type*} [Group G] (x y z : G) :
  x * (y * z) * (x * z)⁻¹ * (x * y * x⁻¹)⁻¹ = 1 := by
  group
example {G : Type*} [AddCommGroup G] (x y z : G) :
  z + x + (y - z - x) = y := by
  abel
--- snippet Morphisms
noncomputable example {G H : Type*} [Group G] [Group H]
    (f : G →* H) (h : Function.Bijective f) :
    G ≃* H :=
  MulEquiv.ofBijective f h
--- snippet Subgroup Examples
example {G : Type*} [Group G] (H : Subgroup G) {x y : G}
  (hx : x ∈ H) (hy : y ∈ H) : x * y ∈ H :=
  H.mul_mem hx hy
example {G : Type*} [Group G] (H : Subgroup G) {x : G}
  (hx : x ∈ H) : x⁻¹ ∈ H :=
  H.inv_mem hx
--- snippet Subgroup Lattice
example {G : Type*} [Group G] (H H' : Subgroup G) :
  (H ⊓ H' : Subgroup G) = (H ∩ H' : Set G) := rfl
example {G : Type*} [Group G] (H H' : Subgroup G) :
  (H ⊔ H' : Subgroup G) = Subgroup.closure (H ∪ H' : Set G) := by
  rw [Subgroup.sup_eq_closure]
--- snippet Subgroup Morphism
example {G H : Type*} [Group G] [Group H] (G' : Subgroup G)
  (f : G →* H) : Subgroup H :=
  Subgroup.map f G'
example {G H : Type*} [Group G] [Group H] (H' : Subgroup H)
  (f : G →* H) : Subgroup G :=
  Subgroup.comap f H'
example {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G) :
    g ∈ MonoidHom.ker f ↔ f g = 1 :=
  f.mem_ker
example {G H : Type*} [Group G] [Group H] (f : G →* H) (h : H) :
    h ∈ MonoidHom.range f ↔ ∃ g : G, f g = h :=
  f.mem_range
--- snippet Conjugate Exercise
def conjugate {G : Type*} [Group G] (x : G) (H : Subgroup G) : Subgroup G where
  carrier := {a : G | ∃ h, h ∈ H ∧ a = x * h * x⁻¹}
  one_mem' := sorry
  inv_mem' := sorry
  mul_mem' := sorry
--- snippet Normal Quotient
example {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
  Group (G ⧸ H) := inferInstance
example {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
  G →* G ⧸ H := QuotientGroup.mk' H
--- snippet Group Isomorphism Theorem
example {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {M : Type*}
  [Group M] (φ : G →* M) (h : N ≤ MonoidHom.ker φ) : G ⧸ N →* M :=
  QuotientGroup.lift N φ h
noncomputable example {G : Type*} [Group G] {M : Type*} [Group M]
  (φ : G →* M) : G ⧸ MonoidHom.ker φ ≃* MonoidHom.range φ :=
  QuotientGroup.quotientKerEquivRange φ
--- snippet Ring
example {R : Type*} [CommRing R] (x y : R) :
  (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * x * y := by ring
example (x y : ℕ) :
  (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * x * y := by ring
--- snippet Ring Morphism
example {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x y : R) :
    f (x + y) = f x + f y := f.map_add x y
example {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : Rˣ →* Sˣ :=
  Units.map f
--- snippet Ideal
example {R : Type*} [CommRing R] (I : Ideal R) : R →+* R ⧸ I :=
  Ideal.Quotient.mk I
example {R : Type*} [CommRing R] {a : R} {I : Ideal R} :
    Ideal.Quotient.mk I a = 0 ↔ a ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem
--- snippet Ring Isomorphism Theorem
example {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R)
  (f : R →+* S) (H : I ≤ RingHom.ker f) : R ⧸ I →+* S :=
  Ideal.Quotient.lift I f H
noncomputable example {R S : Type*} [CommRing R] [CommRing S]
  (f : R →+* S) : R ⧸ RingHom.ker f ≃+* f.range :=
  RingHom.quotientKerEquivRange f
--- snippet Ideal Lattice
variable {R : Type*} [CommRing R] {I J : Ideal R}
example : I + J = I ⊔ J := rfl
example {x : R} : x ∈ I + J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x := by
  simp [Submodule.mem_sup]
example : I * J ≤ J := Ideal.mul_le_left
example : I * J ≤ I := Ideal.mul_le_right
example : I * J ≤ I ⊓ J := Ideal.mul_le_inf
--- snippet Vector Space
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
example (a : K) (u v : V) : a • (u + v) = a • u + a • v :=
  smul_add a u v
example (a b : K) (u : V) : (a + b) • u = a • u + b • u :=
  add_smul a b u
example (a b : K) (u : V) : a • b • u = b • a • u :=
  smul_comm a b u
--- snippet Linear Map
variable {W : Type*} [AddCommGroup W] [Module K W]
variable (φ : V →ₗ[K] W)
example (a : K) (v : V) : φ (a • v) = a • φ v :=
  map_smul φ a v
example (v w : V) : φ (v + w) = φ v + φ w :=
  map_add φ v w
noncomputable example (f : V →ₗ[K] W) (h : Function.Bijective f) :
  V ≃ₗ[K] W :=
  .ofBijective f h
--- snippet Subspace
example (U : Submodule K V) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
  x + y ∈ U :=
  U.add_mem hx hy
example (U : Submodule K V) {x : V} (hx : x ∈ U) (a : K) :
  a • x ∈ U :=
  U.smul_mem a hx
example (E : Submodule K V) : V →ₗ[K] V ⧸ E := E.mkQ
--- snippet Linear Isomorphism Theorem
example (E : Submodule K V) (hφ : E ≤ LinearMap.ker φ) :
  V ⧸ E →ₗ[K] W :=
  E.liftQ φ hφ
noncomputable example :
  (V ⧸ LinearMap.ker φ) ≃ₗ[K] LinearMap.range φ :=
  φ.quotKerEquivRange
--- snippet Subspace Lattice
example (H H' : Submodule K V) :
  (H ⊓ H': Set V) = (H ∩ H' : Set V) := rfl
example (H H' : Submodule K V) :
  (H ⊔ H' : Submodule K V) = Submodule.span K (H ∪ H' : Set V) := by
  simp [Submodule.span_union]
--- snippet Matrix
open Matrix
#eval !![1, 2; 3, 4] *ᵥ ![1, 1] -- ![3, 7]
#eval !![1, 2] *ᵥ ![1, 1]  -- ![3]
#eval  ![1, 1, 1] ᵥ* !![1, 2; 3, 4; 5, 6] -- ![9, 12]
`,me=`--- snippet One
/-- A type with an neutral element. -/
class One (α : Type u) where
  /-- The neutral element of the type. -/
  one : α
instance One.toOfNat1 [One α] : OfNat α (nat_lit 1) where
  ofNat := ‹One α›.1
--- snippet HMul
/-- Hetrogeneous multiplication. -/
class HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMul : α → β → γ
infixl:70 " * "   => HMul.hMul
--- snippet Mul
/-- Homogeneous multiplication. -/
class Mul (α : Type u) where
  mul : α → α → α
instance instHMul [Mul α] : HMul α α α where
  hMul a b := Mul.mul a b
--- snippet Monoid
/-- A semigroup is a type with an associative \`(*)\`. -/
class Semigroup (G : Type u) extends Mul G where
  mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)
/-- A type with an neutral element. -/
class MulOneClass (M : Type u) extends One M, Mul M where
  one_mul : ∀ a : M, 1 * a = a
  mul_one : ∀ a : M, a * 1 = a
/-- A \`Semigroup\` with a neutral element \`1\`. -/
class Monoid (M : Type u) extends Semigroup M, MulOneClass M where
  /-- Raising to the power of a natural number. -/
  npow : ℕ → M → M := npowRecAuto
  npow_zero : ∀ x, npow 0 x = 1 := ...
  npow_succ : ∀ (n : ℕ) (x), npow (n + 1) x = npow n x * x := ...
--- snippet Group
class DivInvMonoid (G : Type u) extends Monoid G, Inv G, Div G where
  ...
class Group (G : Type u) extends DivInvMonoid G where
  inv_mul_cancel : ∀ a : G, a⁻¹ * a = 1
--- snippet Additive
/-- An \`AddSemigroup\` with a neutral element \`0\`. -/
class AddMonoid (M : Type u) extends AddSemigroup M, AddZeroClass M where
  /-- Multiplication by a natural number. -/
  nsmul : ℕ → M → M
  nsmul_zero : ∀ x, nsmul 0 x = 0 := ...
  nsmul_succ : ∀ (n : ℕ) (x), nsmul (n + 1) x = nsmul n x + x := ...
/-- An \`AddMonoid\` with a unary \`-\` satisfying \`-a + a = 0\`. -/
class AddGroup (A : Type u) extends SubNegMonoid A where
  neg_add_cancel : ∀ a : A, -a + a = 0
attribute [to_additive] Group
--- snippet Homomorphism
@[to_additive]
structure OneHom (M : Type*) (N : Type*) [One M] [One N] where
  toFun : M → N
  map_one' : toFun 1 = 1
@[to_additive]
structure MulHom (M : Type*) (N : Type*) [Mul M] [Mul N] where
  toFun : M → N
  map_mul' : ∀ x y, toFun (x * y) = toFun x * toFun y
infixr:25 " →ₙ* " => MulHom
infixr:25 " →ₙ+ " => AddHom
@[to_additive]
structure MonoidHom (M : Type*) (N : Type*) [MulOneClass M] [MulOneClass N] extends
  OneHom M N, M →ₙ* N
infixr:25 " →* " => MonoidHom
infixr:25 " →+ " => AddMonoidHom
--- snippet Subgroup
/-- A subsemigroup is a subset \`s\` of a semigroup \`M\`. -/
structure Subsemigroup (M : Type*) [Mul M] where
  carrier : Set M
  mul_mem' {a b} : a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- A submonoid is a subsemigroup containing 1. -/
structure Submonoid (M : Type*) [MulOneClass M] extends Subsemigroup M where
  one_mem' : (1 : M) ∈ carrier
/-- A subgroup is a submonoid that is closed under \`⁻¹\`. -/
structure Subgroup (G : Type*) [Group G] extends Submonoid G where
  inv_mem' {x} : x ∈ carrier → x⁻¹ ∈ carrier
--- snippet Matrix ops
def add [Add α] X Y : Matrix m n α := fun i j => X i j + Y i j
def zero [Zero α] : Matrix m n α := fun _ _ => 0
def neg [Neg α] X : Matrix m n α := fun i j => -X i j
def transpose (M : Matrix m n α) : Matrix n m α :=
  fun i j => M j i
scoped postfix:1024 "ᵀ" => Matrix.transpose
def diagonal [DecidableEq n] [Zero α] (d : n → α) : Matrix n n α :=
  fun i j => if i = j then d i else 0
`;var ce=a("<h2>Monoids & Groups</h2>"),he=a("<h3>Monoids</h3> <ul><li>A semigroup is a set with an associative operation</li> <li>A monoid is a semigroup with an identity element</li></ul> <!>",1),ge=a("<h3>Groups</h3> <ul><li>A group is a monoid with an inverse for each element</li></ul> <!>",1),ve=a(`<h3>Additive Generation</h3> <p><code>@[to_additive]</code> generates additive versions of
		multiplicative definitions (e.g. <code>mul_comm</code> to <code>add_comm</code>)</p> <!>`,1),fe=a(`<h3>Tactics</h3> <p>Use <code>group</code> multiplicative group identities and <code>abel</code> for (additive) abelian
			group identities</p> <!>`,1),_e=a("<h3>Monoid & Group Homomorphisms</h3> <ul><li>Homomorphisms are structure preserving maps</li> <li>Groups and Monoids share the same Homomorphism typeclass</li></ul> <!>",1),be=a(`<h3>Monoid & Group Isomorphisms</h3> <ul><li><code>MulEquiv</code> and <code>AddEquiv</code> are the typeclasses for monoid/group
				isomorphisms denoted by <code>≃*</code> and <code>≃+</code></li> <li>We can construct an isomorphism from a bijective homomorphism</li></ul> <!>`,1),xe=a(`<h3>Submonoids & Subgroups</h3> <p>A submonoid/subgroup is a subset of the original submonoid/group and closed under its
			operations</p> <!>`,1),ye=a("<h3>Submonoids & Subgroups Examples</h3> <!>",1),Me=a("<h3>Submonoids/Subgroups Lattice</h3> <p>Subgroups form a lattice w.r.t. to set inclusion</p> <!>",1),Ge=a("<h3>Subgroups & Morphisms</h3> <ul><li>Morphisms map subgroups to subgroups</li> <li>Two important subgroups: kernel and range</li></ul> <!>",1),$e=a("<h3>Group conjugation</h3> <p>Exercise: define the conjugate of a subgroup by an element of the ambient group.</p> <!>",1),Se=a("The quotient symbol's shortcut is <code>\\quot</code>.",1),He=a("<h3>Normal Subgroups & Quotients</h3> <ul><li>Normal subgroups are groups invariant under conjugation</li> <li>Normal subgroups are used to construct quotient groups</li></ul> <!> <!>",1),Te=a("<h3>First Isomorphism Theorem</h3> <ul><li>A homomorphism <code>φ : G →* M</code> descends into <code>φ : G/N →* M</code> if <code>N ⊆ ker(φ)</code></li> <li>We get the 1st Isomorphism Theorem if <code>N = ker(φ)</code></li></ul> <!>",1),Re=a("<h2>Rings</h2>"),we=a(`<h3>Ring hierarchy</h3> <ul><li>The ring structure can be defined using <code>AddCommGroup</code>, <code>Monoid</code>, and <code>MulZeroClass</code> classes</li> <li>Mathlib follows a different approach to define intermediate structures (e.g., <code>Semiring</code> and <code>CommSemiring</code>)</li> <li>The <code>ring</code> tactic works with commutative rings, but also supports commutative
				semi-rings (<code>ℕ</code>)</li></ul> <!>`,1),Ie=a("<h3>Ring Morphisms</h3> <ul><li>The type of ring homomorphisms between two (semi)-rings <code>R</code> and <code>S</code> is <code>RingHom R S</code> with notation <code>R →+* S</code></li> <li>The isomorphism variant is <code>RingEquiv</code>, with notation <code>≃+*</code></li></ul> <!>",1),ke=a(`<h3>Ideals & Quotients</h3> <ul><li>While subrings exist in Mathlib, they are not as useful since one cannot quotient a ring by
				a subring.</li> <li>Instead, we use ideals, which are subgroups of the additive group closed under
				multiplication by elements of the ring.</li></ul> <!>`,1),Ae=a(`<h3>First Isomorphism Theorem</h3> <ul><li>For rings, the first isomorphism theorem is similar to the group case, but with the kernel
				of a ring homomorphism being an ideal.</li></ul> <!>`,1),Ne=a("<h3>Ideal Lattice</h3> <ul><li>Ideals form a lattice w.r.t. set inclusion</li> <li>Every ring has two trivial ideals: the zero ideal and the ring itself</li></ul> <!>",1),Ve=a("<h2>Linear Algebra</h2>"),Ke=a("<h3>Vector Spaces</h3> <ul><li>A vector space is a module over a field</li> <li>Mathlib defines vector spaces over a field <code>K</code> as <code>Module K V</code></li></ul> <!>",1),Pe=a("<h3>Linear Maps</h3> <ul><li>The type of linear maps between two vector spaces <code>V</code> and <code>W</code> is <code>LinearMap R S</code> with notation <code>K →ₗ[K] W</code></li> <li>The isomorphism variant is <code>LinearEquiv</code>, with notation <code>≃ₗ[K]</code></li></ul> <!>",1),Ce=a("<h3>Subspaces & Quotients</h3> <ul><li>Subspaces are vector spaces that are closed under addition and scalar multiplication</li> <li>We can use subspaces to define quotient spaces</li></ul> <!>",1),Ee=a(`<h3>First Isomorphism Theorem</h3> <ul><li>Again, the first isomorphism theorem is similar to the group and ring case, but with the
				kernel of a ring homomorphism being a subspace.</li></ul> <!>`,1),Le=a("<h3>Subspace Lattice</h3> <ul><li>Subspaces form a lattice w.r.t. set inclusion</li> <li>Every vector space has two trivial subspaces: the zero subspace and the vector space itself</li></ul> <!>",1),je=a("<h3>Matrices</h3> <p>Matrices are defined as <code>Matrix m n α</code> where <code>m</code> and <code>n</code> are the dimensions and <code>α</code> is the type of the entries</p> <!>",1),qe=a("<h3>Simple Matrix Operations</h3> <p>It's easy to define some basic operations on matrices:</p> <!>",1),Oe=a('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!></section>',1);function De(X,b){ae(b,!1);const x="Abstract and Linear Algebras",p=D(de),d=D(me);var Z={lectureTitle:x};ue();var y=Oe(),h=u(y),Y=m(h);Y.textContent="Abstract and Linear Algebras",c(h);var g=n(h,2),M=m(g);i(M,{children:(o,s)=>{var e=ce();t(o,e)},$$slots:{default:!0}});var G=n(M,2);i(G,{children:(o,s)=>{var e=he(),r=n(u(e),4);l(r,{get code(){return d},key:"Monoid",lines:"1-3|4-7|8-13"}),t(o,e)},$$slots:{default:!0}});var $=n(G,2);i($,{children:(o,s)=>{var e=ge(),r=n(u(e),4);l(r,{get code(){return d},key:"Group"}),t(o,e)},$$slots:{default:!0}});var S=n($,2);i(S,{children:(o,s)=>{var e=ve(),r=n(u(e),4);l(r,{get code(){return d},key:"Additive"}),t(o,e)},$$slots:{default:!0}});var H=n(S,2);i(H,{children:(o,s)=>{var e=fe(),r=n(u(e),4);l(r,{get code(){return p},key:"Group examples"}),t(o,e)},$$slots:{default:!0}});var T=n(H,2);i(T,{children:(o,s)=>{var e=_e(),r=n(u(e),4);l(r,{get code(){return d},key:"Homomorphism",lines:"1-4|5-10|11-15"}),t(o,e)},$$slots:{default:!0}});var R=n(T,2);i(R,{children:(o,s)=>{var e=be(),r=n(u(e),4);l(r,{get code(){return p},key:"Morphisms"}),t(o,e)},$$slots:{default:!0}});var w=n(R,2);i(w,{children:(o,s)=>{var e=xe(),r=n(u(e),4);l(r,{get code(){return d},key:"Subgroup"}),t(o,e)},$$slots:{default:!0}});var I=n(w,2);i(I,{children:(o,s)=>{var e=ye(),r=n(u(e),2);l(r,{get code(){return p},key:"Subgroup Examples"}),t(o,e)},$$slots:{default:!0}});var k=n(I,2);i(k,{children:(o,s)=>{var e=Me(),r=n(u(e),4);l(r,{get code(){return p},key:"Subgroup Lattice"}),t(o,e)},$$slots:{default:!0}});var A=n(k,2);i(A,{children:(o,s)=>{var e=Ge(),r=n(u(e),4);l(r,{get code(){return p},key:"Subgroup Morphism"}),t(o,e)},$$slots:{default:!0}});var N=n(A,2);i(N,{children:(o,s)=>{var e=$e(),r=n(u(e),4);l(r,{get code(){return p},key:"Conjugate Exercise"}),t(o,e)},$$slots:{default:!0}});var V=n(N,2);i(V,{children:(o,s)=>{var e=He(),r=n(u(e),4);l(r,{get code(){return p},key:"Normal Quotient"});var f=n(r,2);le(f,{children:(J,B)=>{_();var re=Se();_(2),t(J,re)},$$slots:{default:!0}}),t(o,e)},$$slots:{default:!0}});var ee=n(V,2);i(ee,{children:(o,s)=>{var e=Te(),r=n(u(e),4);l(r,{get code(){return p},key:"Group Isomorphism Theorem"}),t(o,e)},$$slots:{default:!0}}),c(g);var v=n(g,2),K=m(v);i(K,{children:(o,s)=>{var e=Re();t(o,e)},$$slots:{default:!0}});var P=n(K,2);i(P,{children:(o,s)=>{var e=we(),r=n(u(e),4);l(r,{get code(){return p},key:"Ring"}),t(o,e)},$$slots:{default:!0}});var C=n(P,2);i(C,{children:(o,s)=>{var e=Ie(),r=n(u(e),4);l(r,{get code(){return p},key:"Ring Morphism"}),t(o,e)},$$slots:{default:!0}});var E=n(C,2);i(E,{children:(o,s)=>{var e=ke(),r=n(u(e),4);l(r,{get code(){return p},key:"Ideal"}),t(o,e)},$$slots:{default:!0}});var L=n(E,2);i(L,{children:(o,s)=>{var e=Ae(),r=n(u(e),4);l(r,{get code(){return p},key:"Ring Isomorphism Theorem"}),t(o,e)},$$slots:{default:!0}});var oe=n(L,2);i(oe,{children:(o,s)=>{var e=Ne(),r=n(u(e),4);l(r,{get code(){return p},key:"Ideal Lattice"}),t(o,e)},$$slots:{default:!0}}),c(v);var j=n(v,2),q=m(j);i(q,{children:(o,s)=>{var e=Ve();t(o,e)},$$slots:{default:!0}});var O=n(q,2);i(O,{children:(o,s)=>{var e=Ke(),r=n(u(e),4);l(r,{get code(){return p},key:"Vector Space"}),t(o,e)},$$slots:{default:!0}});var Q=n(O,2);i(Q,{children:(o,s)=>{var e=Pe(),r=n(u(e),4);l(r,{get code(){return p},key:"Linear Map"}),t(o,e)},$$slots:{default:!0}});var z=n(Q,2);i(z,{children:(o,s)=>{var e=Ce(),r=n(u(e),4);l(r,{get code(){return p},key:"Subspace"}),t(o,e)},$$slots:{default:!0}});var F=n(z,2);i(F,{children:(o,s)=>{var e=Ee(),r=n(u(e),4);l(r,{get code(){return p},key:"Linear Isomorphism Theorem"}),t(o,e)},$$slots:{default:!0}});var W=n(F,2);i(W,{children:(o,s)=>{var e=Le(),r=n(u(e),4);l(r,{get code(){return p},key:"Subspace Lattice"}),t(o,e)},$$slots:{default:!0}});var U=n(W,2);i(U,{children:(o,s)=>{var e=je(),r=n(u(e),4);pe(r,{category:"ref",children:(f,J)=>{_();var B=te(`def Matrix (m : Type u) (n : Type u') (α : Type v) : Type max u u' v :=
  m → n → α`);t(f,B)},$$slots:{default:!0}}),t(o,e)},$$slots:{default:!0}});var ne=n(U,2);return i(ne,{children:(o,s)=>{var e=qe(),r=n(u(e),4);l(r,{get code(){return d},key:"Matrix ops"}),t(o,e)},$$slots:{default:!0}}),c(j),t(X,y),se(b,"lectureTitle",x),ie(Z)}export{De as component};
