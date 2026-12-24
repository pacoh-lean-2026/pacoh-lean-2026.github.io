import{a as n,f as a,t as f}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as Se,f as $,a as Pe,c as g,s as t,r as y,n as l}from"../chunks/1v7Msf3L.js";import{b as be}from"../chunks/CcTWKgcm.js";import{i as Ie}from"../chunks/Da_Oyc2e.js";import{S as c,C as _,N as m}from"../chunks/Dhrx1ILH.js";import{d as qe,C as p}from"../chunks/CoEJ802k.js";const ke=`import Mathlib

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
example : (s \\ t) \\ u ⊆ s \\ (t ∪ u) :=
  λ _ ⟨⟨hs, ht'⟩, hu'⟩ =>
    ⟨hs, λ htu => match htu with
      | .inl ht => absurd ht ht'
      | .inr hu => absurd hu hu'
    ⟩
--- snippet Difference'
example : (s \\ t) \\ u ⊆ s \\ (t ∪ u) := by
  rintro x ⟨⟨hs, ht'⟩, hu'⟩
  use hs
  intro htu; cases htu <;> contradiction
--- snippet Reverse Difference
example : (s \\ t) \\ u ⊇ s \\ (t ∪ u) := sorry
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
`;var we=a("<h2>Sets</h2>"),Ee=a("<h3>ZF and Lean Sets</h3> <ul><li>A ZF Set is defined via one of its axioms</li> <li>A Lean Set is a type <code>Set α</code></li> <li>A Lean Set is always the subset of some type</li></ul> <!>",1),Te=a("<h3>Set Builder Notation</h3> <p>The set builder notation defines a set.</p> <!> <p>It's a lambda expression in disguise!</p> <!>",1),Qe=a("We often need to indicate the types of <code>∅</code> and <code>univ</code> since Lean struggles to guess them.",1),Ue=a("<h3>The Empty Set and Universal Set</h3> <!> <!>",1),Ae=a(`The union symbol's shortcut is <code>\\cup</code>, the intersection's is <code>\\cap</code>, the subset is <code>\\subset</code>, and membership
         is <code>\\in</code>.`,1),Ze=a("<h3>Unions, Intersections, Complements</h3> <!> <!>",1),De=a("<h3>Destructing sets</h3> <p>Remember that a set is just a boolean predicate</p> <!>",1),Ve=a(`Lean performs <b>definitional reduction</b>: The <code>intro</code> tactic forces Lean to expand the definition of subset and membership
         operators.`,1),ve=a("<h3>Destructing sets</h3> <!> <!>",1),ze=a(`<code>simp only</code> tells <code>simp</code> to only use listed
         theorems.`,1),Oe=a("<h3>Unions</h3> <p>A <code>Union</code> is an <code>Or</code></p> <!>",1),Ce=a(`The vertical bar in <code>rintro ⟨_, ht | hu⟩</code> destructs <code>Or</code> and generates one goal for each case. It is a
         short-hand for <code>cases</code>.`,1),Le=a("<h3>Unions</h3> <!> <!>",1),q=a("<h3>Exercise</h3> <!>",1),Fe=a("The <code>ext</code> tactic invokes a <i>extensionality theorem</i>, marked with <code>@[ext]</code>.",1),Ne=a("<h3>Extensionality</h3> <p>Two sets are equal when they have the same elements.</p> <!> <!>",1),Re=a(`In each generated goal of <code>constructor</code>, <code>h1</code> has
         a different type.`,1),Me=a("<h3>Extensionality</h3> <!> <!>",1),je=a("<h3>Difference</h3> <!>",1),Be=a(`The <code>use</code> tactic is like <code>constructor</code>, but it
         passes its arguments to the constructor.`,1),He=a("<h3>Difference</h3> <!> <!>",1),We=a("<h2>Applications of Sets</h2>"),Ge=a("<h3>Example: Even and Odd</h3> <!>",1),Je=a("The shorthand is <code>𝒫 s</code> which can be typed with <code>\\powerset</code>.",1),Ke=a("<h3>Powerset</h3> <p>The powerset is the set of all subsets of a set.</p> <!> <!>",1),Xe=a("The indexed union symbol is ⋃ (<code>\\bigcup</code>). <code>⋂</code> (<code>\\bigcap</code>) denotes indexed intersection.",1),Ye=a(`<h3>Indexed Unions and Intersections</h3> <p>If <code>A : α →  Set β</code>, <code>⋃ i, A i</code> denotes their
      union. Intersection is analogous.</p> <!> <!>`,1),et=a(`<code>rcases</code> performs <code>cases</code> recursively according
         to a pattern. Here <code>cases</code> would suffice, but we use <code>rcases</code> to avoid having to rename <code>i</code>.`,1),tt=a("<h3>Indexed Union</h3> <!> <!>",1),rt=a("<h3>Bounded Indexed Unions and Intersections</h3> <!>",1),ot=a("The <i>divides</i> symbol <code>∣</code> must be typed with <code>\\|</code> and not just <code>|</code>!",1),nt=a(`<h3>Indexed Intersection</h3> <p><code>simp</code> automatically reduces set memberships and
      union/intersections to predicates.</p> <!> <!>`,1),st=a("<h3>Exercise</h3> <p>Prove this example with <code>Nat.exists_infinite_primes</code></p> <!>",1),at=a("<h2>Functions</h2>"),it=a("<code>preimage f s</code> can also be typed with <code>f ⁻¹' s</code> (<code>\\-1'</code>). <code>image f s</code> can also be <code>f '' s</code>.",1),dt=a("<h3>Image and Pre-Image</h3> <!> <!>",1),lt=a("<h3>Preimage of Intersection</h3> <!>",1),ct=a("<h3>Preimage of Image</h3> <!>",1),ut=a("<h2>Quotients</h2>"),ht=a(`<h3>Examples</h3> <p>Quotients exist everywhere in mathematics</p> <ul><li>$\\Int/p\\Int$ is the quotient field defined by the equivalence
         relation $x \\equiv y \\mod p$</li> <li>$\\mathrm L^p$ spaces are the quotient w.r.t. the "equal almost
         everywhere" relation</li> <li>The real number torus $\\mathbb T$ ($[0,1]$ with $0 = 1$) is useful
         in Fourier analysis</li></ul>`,1),$t=a("<h3>Setoid</h3> <p>A Setoid is a type equipped with an equivalence relation</p> <!>",1),vt=a("<h3>The $\\Int_5$ Setoid</h3> <!>",1),pt=a(`<code>Quotient.mk a</code> can also be written as <code>⟦a⟧</code>,
         which is an <b>equivalence class</b>. Type the brackets with <code>[[ ]]</code>.`,1),ft=a("<h3>Axioms</h3> <!> <!>",1),_t=a("<h3>The $\\Int_5$ Quotient</h3> <!>",1),mt=a("<h3>Quotient Soundness</h3> <!>",1),xt=a("<h3><code>Quotient.lift</code></h3> <!>",1),gt=a("<h3>Functions on the Quotient</h3> <!> <!>",1),yt=a("The <code>⋯</code> is a proof term which is hidden. Use <code>set_option pp.proofs true</code> to see it.",1),St=a("<h3>Quotient Elimination</h3> <p>Proofs on quotients are based on <code>Quotient.rec</code> <!> <!> <!></p>",1),Pt=a("<h3>Quotient Elimination</h3> <!>",1),bt=a('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section>',1);function Ut(pe,k){Se(k,!1);const w="Proof Montage: Theory of Sets",v=qe(ke);var fe={lectureTitle:w};Ie();var E=bt(),S=$(E),_e=g(S);_e.textContent="Proof Montage: Theory of Sets",y(S);var P=t(S,2),T=g(P);c(T,{children:(o,u)=>{var e=we();n(o,e)},$$slots:{default:!0}});var Q=t(T,2);c(Q,{children:(o,u)=>{var e=Ee(),r=t($(e),4);_(r,{category:"ref",children:(d,i)=>{l();var h=f(`def Set (α : Type u) := α → Prop
def Mem (s : Set α) (a : α) : Prop := s a
def Subset (s₁ s₂ : Set α) := ∀ ⦃a⦄, a ∈ s₁ → a ∈ s₂`);n(d,h)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var U=t(Q,2);c(U,{children:(o,u)=>{var e=Te(),r=t($(e),4);_(r,{category:"example",children:(i,h)=>{l();var s=f();s.nodeValue=`
{ x | p x }
`,n(i,s)},$$slots:{default:!0}});var d=t(r,4);_(d,{category:"example",children:(i,h)=>{l();var s=f();s.nodeValue=`
λ x, p x
`,n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var A=t(U,2);c(A,{children:(o,u)=>{var e=Ue(),r=t($(e),2);p(r,{get code(){return v},key:"Empty and Univ"});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{l();var s=Qe();l(4),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var Z=t(A,2);c(Z,{children:(o,u)=>{var e=Ze(),r=t($(e),2);_(r,{category:"ref",children:(i,h)=>{l();var s=f();s.nodeValue=`
def union (s₁ s₂ : Set α) : Set α := {a | a ∈ s₁ ∨ a ∈ s₂}
def inter (s₁ s₂ : Set α) : Set α := {a | a ∈ s₁ ∧ a ∈ s₂}
def compl (s : Set α) : Set α := {a | a ∉ s}
def diff (s t : Set α) : Set α := {a ∈ s | a ∉ t}
`,n(i,s)},$$slots:{default:!0}});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{l();var s=Ae();l(8),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var D=t(Z,2);c(D,{animate:!0,children:(o,u)=>{var e=De(),r=t($(e),4);p(r,{get code(){return v},key:"Subset-Intersection"}),n(o,e)},$$slots:{default:!0}});var V=t(D,2);c(V,{animate:!0,children:(o,u)=>{var e=ve(),r=t($(e),2);p(r,{get code(){return v},key:"Subset-Intersection'"});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{l();var s=Ve();l(4),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var z=t(V,2);c(z,{animate:!0,children:(o,u)=>{var e=ve(),r=t($(e),2);p(r,{get code(){return v},key:"Subset-Intersection''"});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{var s=ze();l(3),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var O=t(z,2);c(O,{animate:!0,children:(o,u)=>{var e=Oe(),r=t($(e),4);p(r,{get code(){return v},key:"Inclusion-Exclusion"}),n(o,e)},$$slots:{default:!0}});var C=t(O,2);c(C,{animate:!0,children:(o,u)=>{var e=Le(),r=t($(e),2);p(r,{get code(){return v},key:"Inclusion-Exclusion'"});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{l();var s=Ce();l(6),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var L=t(C,2);c(L,{children:(o,u)=>{var e=q(),r=t($(e),2);p(r,{get code(){return v},key:"Reverse I-E"}),n(o,e)},$$slots:{default:!0}});var F=t(L,2);c(F,{animate:!0,children:(o,u)=>{var e=Ne(),r=t($(e),4);p(r,{get code(){return v},key:"Extensionality"});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{l();var s=Fe();l(6),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var N=t(F,2);c(N,{animate:!0,children:(o,u)=>{var e=Me(),r=t($(e),2);p(r,{get code(){return v},key:"Extensionality'"});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{l();var s=Re();l(4),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var R=t(N,2);c(R,{animate:!0,id:"diff",children:(o,u)=>{var e=je(),r=t($(e),2);p(r,{get code(){return v},key:"Difference"}),n(o,e)},$$slots:{default:!0}});var M=t(R,2);c(M,{animate:!0,id:"diff",children:(o,u)=>{var e=He(),r=t($(e),2);p(r,{get code(){return v},key:"Difference'"});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{l();var s=Be();l(4),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var me=t(M,2);c(me,{animate:!0,children:(o,u)=>{var e=q(),r=t($(e),2);p(r,{get code(){return v},key:"Reverse Difference"}),n(o,e)},$$slots:{default:!0}}),y(P);var b=t(P,2),j=g(b);c(j,{children:(o,u)=>{var e=We();n(o,e)},$$slots:{default:!0}});var B=t(j,2);c(B,{children:(o,u)=>{var e=Ge(),r=t($(e),2);p(r,{get code(){return v},key:"Even and Odd"}),n(o,e)},$$slots:{default:!0}});var H=t(B,2);c(H,{children:(o,u)=>{var e=Ke(),r=t($(e),4);_(r,{category:"ref",children:(i,h)=>{l();var s=f();s.nodeValue=`
def powerset (s : Set α) : Set (Set α) := {t | t ⊆ s}
`,n(i,s)},$$slots:{default:!0}});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{l();var s=Je();l(4),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var W=t(H,2);c(W,{children:(o,u)=>{var e=Ye(),r=t($(e),4);_(r,{category:"ref",children:(i,h)=>{l();var s=f();s.nodeValue=`
@[simp] theorem mem_iUnion {x : α} {s : ι → Set α} : (x ∈ ⋃ i, s i) ↔ ∃ i, x ∈ s i
@[simp] theorem mem_iInter {x : α} {s : ι → Set α} : (x ∈ ⋂ i, s i) ↔ ∀ i, x ∈ s i
`,n(i,s)},$$slots:{default:!0}});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{l();var s=Xe();l(6),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var G=t(W,2);c(G,{children:(o,u)=>{var e=tt(),r=t($(e),2);p(r,{get code(){return v},key:"Indexed Union"});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{var s=et();l(9),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var J=t(G,2);c(J,{children:(o,u)=>{var e=rt(),r=t($(e),2);_(r,{category:"ref",children:(d,i)=>{l();var h=f();h.nodeValue=`
theorem Set.mem_biUnion {s : Set α} {t : α → Set β} {x : α} {y : β} (xs : x ∈ s) (ytx : y ∈ t x) :
    y ∈ ⋃ x ∈ s, t x :=
theorem Set.mem_biInter {s : Set α} {t : α → Set β} {y : β} (h : ∀ x ∈ s, y ∈ t x) :
    y ∈ ⋂ x ∈ s, t x
`,n(d,h)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var K=t(J,2);c(K,{children:(o,u)=>{var e=nt(),r=t($(e),4);p(r,{get code(){return v},key:"Indexed Intersection"});var d=t(r,2);m(d,{children:(i,h)=>{l();var s=ot();l(8),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var xe=t(K,2);c(xe,{children:(o,u)=>{var e=st(),r=t($(e),4);p(r,{get code(){return v},key:"Euclid's Theorem"}),n(o,e)},$$slots:{default:!0}}),y(b);var I=t(b,2),X=g(I);c(X,{children:(o,u)=>{var e=at();n(o,e)},$$slots:{default:!0}});var Y=t(X,2);c(Y,{children:(o,u)=>{var e=dt(),r=t($(e),2);_(r,{category:"ref",children:(i,h)=>{l();var s=f();s.nodeValue=`
def image {β : Type v} (f : α → β) (s : Set α) : Set β
  := {f a | a ∈ s} -- {x | ∃ a ∈ s, f a = x}
def preimage (f : α → β) (s : Set β) : Set α
  := {x | f x ∈ s}
`,n(i,s)},$$slots:{default:!0}});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{var s=it();l(9),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var ee=t(Y,2);c(ee,{children:(o,u)=>{var e=lt(),r=t($(e),2);p(r,{get code(){return v},key:"Pre-Intersection"}),n(o,e)},$$slots:{default:!0}});var te=t(ee,2);c(te,{children:(o,u)=>{var e=ct(),r=t($(e),2);p(r,{get code(){return v},key:"Pre-Image of Image"}),n(o,e)},$$slots:{default:!0}});var ge=t(te,2);c(ge,{children:(o,u)=>{var e=q(),r=t($(e),2);p(r,{get code(){return v},key:"Image of Pre-Image"}),n(o,e)},$$slots:{default:!0}}),y(I);var re=t(I,2),oe=g(re);c(oe,{children:(o,u)=>{var e=ut();n(o,e)},$$slots:{default:!0}});var ne=t(oe,2);c(ne,{children:(o,u)=>{var e=ht();l(4),n(o,e)},$$slots:{default:!0}});var se=t(ne,2);c(se,{children:(o,u)=>{var e=$t(),r=t($(e),4);_(r,{category:"ref",children:(d,i)=>{l();var h=f();h.nodeValue=`
structure Equivalence {α : Sort u} (r : α → α → Prop) : Prop where
  refl  : ∀ x, r x x
  symm  : ∀ {x y}, r x y → r y x
  trans : ∀ {x y z}, r x y → r y z → r x z
class Setoid (α : Sort u) where
  r : α → α → Prop
  iseqv : Equivalence r
`,n(d,h)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var ae=t(se,2);c(ae,{children:(o,u)=>{var e=vt(),r=t($(e),2);p(r,{get code(){return v},key:"Z5 Setoid"}),n(o,e)},$$slots:{default:!0}});var ie=t(ae,2);c(ie,{children:(o,u)=>{var e=ft(),r=t($(e),2);_(r,{category:"ref",children:(i,h)=>{l();var s=f();s.nodeValue=`
Quotient.{u} {α : Sort u} (s : Setoid α) : Sort u
Quotient.mk.{u} {α : Sort u} (s : Setoid α) (a : α) :
  Quotient s
`,n(i,s)},$$slots:{default:!0}});var d=t(r,2);m(d,{category:"math",children:(i,h)=>{var s=pt();l(7),n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var de=t(ie,2);c(de,{children:(o,u)=>{var e=_t(),r=t($(e),2);p(r,{get code(){return v},key:"Z5 Quotient"}),n(o,e)},$$slots:{default:!0}});var le=t(de,2);c(le,{children:(o,u)=>{var e=mt(),r=t($(e),2);_(r,{category:"ref",children:(d,i)=>{l();var h=f();h.nodeValue=`
axiom Quotient.sound : ∀ {α : Sort u} {r : α → α → Prop} {a b : α},
  r a b → ⟦a⟧ = ⟦b⟧
`,n(d,h)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var ce=t(le,2);c(ce,{children:(o,u)=>{var e=xt(),r=t($(e),2);_(r,{category:"ref",children:(d,i)=>{l();var h=f();h.nodeValue=`
Quotient.lift.{u, v} {α : Sort u} {β : Sort v} {s : Setoid α} (f : α → β) :
  (∀ (a b : α), a ≈ b → f a = f b) → Quotient s → β
`,n(d,h)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var ue=t(ce,2);c(ue,{children:(o,u)=>{var e=gt(),r=t($(e),2);p(r,{get code(){return v},key:"Z5 Square"});var d=t(r,2);_(d,{category:"message",children:(i,h)=>{l();var s=f("4");n(i,s)},$$slots:{default:!0}}),n(o,e)},$$slots:{default:!0}});var he=t(ue,2);c(he,{children:(o,u)=>{var e=St(),r=t($(e),2),d=t(g(r),3);_(d,{category:"example",children:(s,$e)=>{l();var x=f("#check Quotient.rec");n(s,x)},$$slots:{default:!0}});var i=t(d,2);_(i,{category:"message",children:(s,$e)=>{l();var x=f();x.nodeValue=`
Quotient.rec.{u, v} {α : Sort u} {s : Setoid α}
    {motive : Quotient s → Sort v}
    (f : (a : α) → motive (Quotient.mk s a))
    (h : ∀ (a b : α) (p : a ≈ b), ⋯ ▸ f a = f b)
    (q : Quotient s) : motive q
`,n(s,x)},$$slots:{default:!0}});var h=t(i,2);m(h,{category:"math",children:(s,$e)=>{l();var x=yt();l(4),n(s,x)},$$slots:{default:!0}}),y(r),n(o,e)},$$slots:{default:!0}});var ye=t(he,2);return c(ye,{children:(o,u)=>{var e=Pt(),r=t($(e),2);p(r,{get code(){return v},key:"Square Totient"}),n(o,e)},$$slots:{default:!0}}),y(re),n(pe,E),be(k,"lectureTitle",w),Pe(fe)}export{Ut as component};
