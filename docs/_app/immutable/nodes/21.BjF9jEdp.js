import{a,f as o,t as m}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as Pe,f as u,a as Ne,c as x,s as t,r as y,n as h}from"../chunks/1v7Msf3L.js";import{b as qe}from"../chunks/CcTWKgcm.js";import{i as ze}from"../chunks/Da_Oyc2e.js";import{S as i,N as $,C as v}from"../chunks/Dhrx1ILH.js";import{d as Se,C as f}from"../chunks/CoEJ802k.js";import{A as Ce}from"../chunks/Cy-fJMxu.js";const ke=`section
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
`;var we=o("<h2>Proof Irrelevance</h2>"),Te=o(`Use <code>#reduce</code> to β-reduce a term and unfold its definition.
			Although proofs cannot evaluate like programs, they can still reduce
			like programs.`,1),Ee=o("<h3>Proof Reduce</h3> <!> <!>",1),Ae=o("<h3>Proof Irrelevance</h3> <p>Any two proofs of the same proposition are completely interchangeable.</p> <!>",1),Ie=o("<h3>Proof Irrelevance</h3> <!> <p>You cannot extract which path was used to prove an <code>Or</code></p> <!>",1),Me=o("<h3>Proof Irrelevance</h3> <!>",1),Re=o(`<h3>Subsingleton Elimination</h3> <p>A proposition type is a <code>Subsingleton</code> when it has at most
			one constructor</p> <ul><li><code>True</code> is a subsingleton (1 constructor)</li> <li><code>False</code> is a subsingleton (0 constructors)</li> <li><code>And</code> is a subsingleton (1 constructor)</li> <li><code>Or</code> is a not subsingleton (2 constructors)</li></ul>`,1),Ve=o("<h3>Subsingleton Elimination</h3> <!> <!>",1),Fe=o('<h3>Extensionality</h3> <p><a href="https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/">Propositions</a> which are logically equivalent are equal.</p> <!>',1),Le=o(`<h3>A Word of Caution</h3> <p>CIC + Choice is equiconsistent with ZFC + Finitely many inaccessible ordinals. <a href="https://github.com/digama0/lean-type-theory/releases">Mario
				Carneiro's Thesis</a></p> <aside class="notes">Equiconsistent means if you can prove in one you can prove another.

			For the constructivists, finitists, ultrafinitists, and axiom of choice
			skeptics, Lean's Mathlib makes rather liberal use of the Axiom of
			Choice. Use Agda if you want to avert this.</aside>`,1),De=o("<h2>Equality and Natural Numbers</h2>"),Oe=o("<h3>Equality and Congruence</h3> <!>",1),Xe=o("<h3>Reflexivity</h3> <!>",1),He=o("A <b>motive</b> is a generalization of the current proof target.",1),_e=o("<h3>Substitution</h3> <!> <!>",1),Ue=o(`Type in <code>▸</code> with <code>\\t</code>. This is a syntactic sugar
			for <code>Eq.subst</code>, but the motive is inferred from the type itself.`,1),Ye=o("<h3>Congruence</h3> <!>",1),Ge=o("<h3>Congruence + Reflexivity</h3> <!>",1),Be=o("<h3>The Natural Numbers</h3> <p>Lean's built in <code>Nat</code> type has operators and theorems</p> <!>",1),We=o('<h3>Techniques of Finding Theorems</h3> <ul><li class="fragment">Functions are named in <code>camelCase</code>. Theorems are named in <code>snake_case</code></li> <li class="fragment">Theorems about a function are usually next to it. e.g. <code>Nat.le</code> and <code>Nat.le_of_succ_le</code></li> <li class="fragment"><a href="https://lean-lang.org/doc/reference/latest/Basic-Types/#basic-types">Lean Reference Manual</a></li> <li class="fragment"><a href="https://leanprover-community.github.io/mathlib4_docs/index.html">Mathlib Reference Manual</a></li> <li class="fragment"><a href="https://loogle.lean-lang.org/">Loogle</a></li></ul>',1),je=o("<h3>Example</h3> <!>",1),Qe=o("<h2>Tactics</h2>"),Ze=o("<h3>Incremental Proofs</h3> <!> <!>",1),Je=o(`<h3>Metavariables and Goals</h3> <p>Each "expected type" is a <b>goal</b>, represented by <code>MVarId</code></p> <!> <aside class="notes">I'll discuss in depth about what goals are in the metaprogramming section.</aside>`,1),Ke=o("<h3>Tactics</h3> <p>A tactic is a function that modifies the set of current goals.</p> <!> <!>",1),et=o(`The <code>intros</code> tactic introduces all binders in the current
			target. Most tactics work backwards from the goal.`,1),tt=o("<h3><code>by</code>-block</h3> <!> <!> <!>",1),rt=o("<h3><code>intro</code> tactic</h3> ",1),nt=o("<h3><code>assumption</code> tactic</h3> <!>",1),at=o("<h3><code>assumption</code> tactic</h3> ",1),ot=o(`The French quotes <code>‹p›</code> is short for <code>show p by
			assumption</code>. Type them using <code>\\f&lt;</code> and <code>\\f&gt;</code>.`,1),st=o("<h3><code>assumption</code> tactic</h3> <!> <!>",1),lt=o("<h3>Natural Number Revisited</h3> <!> <!>",1),it=o("<h3><code>exact</code> tactic</h3> ",1),ct=o("<h3><code>exact</code> tactic</h3> <!>",1),me=o("<h3><code>apply</code> tactic</h3> <!>",1),dt=o("<h3>Exercise</h3> <p>Find out what <code>contrapose</code> does</p>",1),pt=o("<h2>Subtyping</h2>"),ut=o("You can also write <code>Subtype p</code> as <code></code>",1),ht=o("<h3><code>Subtype</code></h3> <!> <!>",1),_t=o("<h3>Example: Hash Map</h3> <p>Subtyping is useful for proving program correctness</p> <!>",1),mt=o(`<code>if h : cond</code> extracts the <i>witness</i> of <code>cond</code> and stores it in <code>h</code>. You can do this
			because <code>&lt;</code> is <code>Decidable</code>.`,1),ft=o("<h3>Clamp</h3> <!> <!>",1),vt=o("<h3>Clamp</h3> <p>Subtyping provides a way for a function to ensure properties on its output</p> <!>",1),$t=o(`<h3>Requires/Ensures Paradigm</h3> <p>A function can take as arguments, proofs about its requirements, and
		outputs a subtype as guarantees.</p> <!> <!>`,1),gt=o("<h3>Example: Finite Numbers</h3> <p>A natural number $i$ with proof $0 \\leq i \\lt n$</p> <!>",1),xt=o("<h3>Example: <code>List.get</code></h3> <!>",1),yt=o('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!></section>',1);function wt(fe,z){Pe(z,!1);const S="Congruence and Subtyping",_=Se(ke);var ve={lectureTitle:S};ze();var C=yt(),b=u(C),$e=x(b);$e.textContent="Congruence and Subtyping",y(b);var P=t(b,2),k=x(P);i(k,{children:(r,c)=>{var e=we();a(r,e)},$$slots:{default:!0}});var w=t(k,2);i(w,{children:(r,c)=>{var e=Ee(),n=t(u(e),2);f(n,{get code(){return _},key:"Proof Reduce"});var s=t(n,2);$(s,{category:"math",children:(d,l)=>{h();var p=Te();h(2),a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var T=t(w,2);i(T,{animate:!0,children:(r,c)=>{var e=Ae(),n=t(u(e),4);$(n,{category:"program",children:(s,d)=>{h();var l=m("Variables of proposition types (i.e. proofs) take up no memory when compiled.");a(s,l)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var E=t(T,2);i(E,{animate:!0,children:(r,c)=>{var e=Ie(),n=t(u(e),2);v(n,{category:"ref",children:(d,l)=>{h();var p=m(`inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b`);a(d,p)},$$slots:{default:!0}});var s=t(n,4);f(s,{get code(){return _},key:"Irrelevance",hasError:"true"}),a(r,e)},$$slots:{default:!0}});var A=t(E,2);i(A,{animate:!0,children:(r,c)=>{var e=Me(),n=t(u(e),2);f(n,{get code(){return _},key:"Or.comm"}),a(r,e)},$$slots:{default:!0}});var I=t(A,2);i(I,{animate:!0,id:"subsingleton",children:(r,c)=>{var e=Re();h(4),a(r,e)},$$slots:{default:!0}});var M=t(I,2);i(M,{animate:!0,id:"subsingleton",children:(r,c)=>{var e=Ve(),n=t(u(e),2);v(n,{category:"ref",children:(d,l)=>{h();var p=m(`structure And (a b : Prop) : Prop where
  intro ::
  left : a
  right : b`);a(d,p)},$$slots:{default:!0}});var s=t(n,2);f(s,{get code(){return _},key:"Subsingleton"}),a(r,e)},$$slots:{default:!0}});var R=t(M,2);i(R,{children:(r,c)=>{var e=Fe(),n=t(u(e),4);v(n,{category:"ref",children:(s,d)=>{h();var l=m();l.nodeValue=`
			axiom propext {a b : Prop} : (a ↔ b) → a = b
			`,a(s,l)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var ge=t(R,2);i(ge,{children:(r,c)=>{var e=Le();h(4),a(r,e)},$$slots:{default:!0}}),y(P);var N=t(P,2),V=x(N);i(V,{children:(r,c)=>{var e=De();a(r,e)},$$slots:{default:!0}});var F=t(V,2);i(F,{children:(r,c)=>{var e=Oe(),n=t(u(e),2);v(n,{category:"ref",children:(s,d)=>{h();var l=m();l.nodeValue=`
rfl.{u} {α : Sort u} {a : α} : a = a

Eq.mp.{u} {α β : Sort u} (h : α = β) (a : α) : β
Eq.mpr.{u} {α β : Sort u} (h : α = β) (b : β) : α
congrArg.{u, v} {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β) (h : a₁ = a₂) : f a₁ = f a₂
`,a(s,l)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var L=t(F,2);i(L,{children:(r,c)=>{var e=Xe(),n=t(u(e),2);f(n,{get code(){return _},key:"Reflexivity"}),a(r,e)},$$slots:{default:!0}});var D=t(L,2);i(D,{animate:!0,children:(r,c)=>{var e=_e(),n=t(u(e),2);f(n,{get code(){return _},key:"Substitution"});var s=t(n,2);$(s,{category:"math",children:(d,l)=>{h();var p=He();h(2),a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var O=t(D,2);i(O,{animate:!0,children:(r,c)=>{var e=_e(),n=t(u(e),2);f(n,{get code(){return _},key:"Substitution'"});var s=t(n,2);$(s,{category:"math",children:(d,l)=>{h();var p=Ue();h(6),a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var X=t(O,2);i(X,{children:(r,c)=>{var e=Ye(),n=t(u(e),2);f(n,{get code(){return _},key:"Congruence"}),a(r,e)},$$slots:{default:!0}});var H=t(X,2);i(H,{children:(r,c)=>{var e=Ge(),n=t(u(e),2);f(n,{get code(){return _},key:"Congruence-Rfl"}),a(r,e)},$$slots:{default:!0}});var U=t(H,2);i(U,{children:(r,c)=>{var e=Be(),n=t(u(e),4);v(n,{category:"ref",children:(s,d)=>{h();var l=m();l.nodeValue=`
Nat.le_refl (n : Nat) : n ≤ n
Nat.le_of_succ_le {n m : Nat} (h : n.succ ≤ m) : n ≤ m
Nat.add_comm (n m : Nat) : n + m = m + n
`,a(s,l)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var Y=t(U,2);i(Y,{children:(r,c)=>{var e=We();h(2),a(r,e)},$$slots:{default:!0}});var xe=t(Y,2);i(xe,{children:(r,c)=>{var e=je(),n=t(u(e),2);f(n,{get code(){return _},key:"Nat-le-mul-2"}),a(r,e)},$$slots:{default:!0}}),y(N);var q=t(N,2),G=x(q);i(G,{children:(r,c)=>{var e=Qe();a(r,e)},$$slots:{default:!0}});var B=t(G,2);i(B,{children:(r,c)=>{var e=Ze(),n=t(u(e),2);f(n,{get code(){return _},key:"Incremental"});var s=t(n,2);v(s,{category:"message",children:(d,l)=>{h();var p=m(`p q : Prop
⊢ p ∨ q → q ∨ p`);a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var W=t(B,2);i(W,{children:(r,c)=>{var e=Je(),n=t(u(e),4);v(n,{category:"ref",children:(s,d)=>{h();var l=m();l.nodeValue=`
structure Tactic.State where
  goals : List MVarId
abbrev TacticM := ReaderT ... $ StateRefT TacticM.State ...
`,a(s,l)},$$slots:{default:!0}}),h(2),a(r,e)},$$slots:{default:!0}});var j=t(W,2);i(j,{children:(r,c)=>{var e=Ke(),n=t(u(e),4);v(n,{category:"ref",children:(d,l)=>{h();var p=m();p.nodeValue=`
abbrev Tactic := Syntax → TacticM Unit
`,a(d,p)},$$slots:{default:!0}});var s=t(n,2);$(s,{category:"math",children:(d,l)=>{h();var p=m("Most tactics do not generate return values, but in principle they can.");a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var Q=t(j,2);i(Q,{children:(r,c)=>{var e=tt(),n=t(u(e),2);f(n,{get code(){return _},key:"Intro"});var s=t(n,2);v(s,{category:"message",children:(l,p)=>{h();var g=m(`theorem or_comm_1 : ∀ (p q : Prop), p ∨ q → q ∨ p :=
fun p q => sorry`);a(l,g)},$$slots:{default:!0}});var d=t(s,2);$(d,{category:"math",children:(l,p)=>{h();var g=et();h(2),a(l,g)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var Z=t(Q,2);i(Z,{children:(r,c)=>{var e=rt(),n=t(u(e));n.nodeValue=` 
		\\[
			\\frac{
				?1 \\vdash \\forall x: T, U
			}{
				?1 := \\lambda x : T, ?2 \\quad ?2 \\vdash U
			} \\mathsf{intro}
		\\]
		`,a(r,e)},$$slots:{default:!0}});var J=t(Z,2);i(J,{animate:!0,children:(r,c)=>{var e=nt(),n=t(u(e),2);f(n,{get code(){return _},key:"Assumption"}),a(r,e)},$$slots:{default:!0}});var K=t(J,2);i(K,{animate:!0,children:(r,c)=>{var e=at(),n=t(u(e));n.nodeValue=` 
		\\[
			\\frac{
				?1 \\vdash X \\quad
				(x : X) \\in \\Gamma
			}{
				?1 := x
			} \\mathsf{assumption}
		\\]
		`,a(r,e)},$$slots:{default:!0}});var ee=t(K,2);i(ee,{animate:!0,children:(r,c)=>{var e=st(),n=t(u(e),2);f(n,{get code(){return _},key:"Assumption-Quote"});var s=t(n,2);$(s,{category:"math",children:(d,l)=>{h();var p=ot();h(8),a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var te=t(ee,2);i(te,{children:(r,c)=>{var e=lt(),n=t(u(e),2);f(n,{get code(){return _},key:"Nat-le-mul-2'"});var s=t(n,2);$(s,{category:"math",children:(d,l)=>{h();var p=m("We use the French bracket notation to make the proof more readable.");a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var re=t(te,2);i(re,{animate:!0,children:(r,c)=>{var e=it(),n=t(u(e));n.nodeValue=` 
		\\[
			\\frac{
				?1 \\vdash X
				\\quad
				E[\\Gamma] \\vdash x : X
			}{
				?1 := x
			} \\mathsf{exact}\\, x
		\\]
		`,a(r,e)},$$slots:{default:!0}});var ne=t(re,2);i(ne,{animate:!0,children:(r,c)=>{var e=ct(),n=t(u(e),2);f(n,{get code(){return _},key:"Exact"}),a(r,e)},$$slots:{default:!0}});var ae=t(ne,2);i(ae,{animate:!0,children:(r,c)=>{var e=me(),n=t(u(e));n.nodeValue=` 
		\\[
			\\frac{
				?0 \\vdash Y
				\\quad
				E[\\Gamma] \\vdash f : \\forall (x_1 : X_1, \\cdots, x_n : X_n), Y
			}{
				?0 := f (\\htmlId{apply-next}{?1, \\dots, ?n}) \\quad
				?i : X_i
			} \\mathsf{apply}\\, f
		\\]
		 `;var s=t(n);Ce(s,{target:"apply-next",color:"darkgreen",below:!0,children:(d,l)=>{h();var p=m("Filtered by type unification");a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var oe=t(ae,2);i(oe,{animate:!0,children:(r,c)=>{var e=me(),n=t(u(e),2);f(n,{get code(){return _},key:"Apply"}),a(r,e)},$$slots:{default:!0}});var ye=t(oe,2);i(ye,{children:(r,c)=>{var e=dt();h(2),a(r,e)},$$slots:{default:!0}}),y(q);var se=t(q,2),le=x(se);i(le,{children:(r,c)=>{var e=pt();a(r,e)},$$slots:{default:!0}});var ie=t(le,2);i(ie,{children:(r,c)=>{var e=ht(),n=t(u(e),2);v(n,{category:"ref",children:(d,l)=>{h();var p=m();p.nodeValue=`
structure Subtype {α : Sort u} (p : α → Prop) where
  val : α
  property : p val
`,a(d,p)},$$slots:{default:!0}});var s=t(n,2);$(s,{category:"math",children:(d,l)=>{h();var p=ut(),g=t(u(p),3);g.textContent="{x : α // p x}",a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var ce=t(ie,2);i(ce,{children:(r,c)=>{var e=_t(),n=t(u(e),4);v(n,{category:"ref",children:(s,d)=>{h();var l=m();l.nodeValue=`
-- Std.Data.DHashMap.Basic
def DHashMap (α : Type u) (β : α → Type v) [BEq α] [Hashable α] :=
  { m : DHashMap.Raw α β // m.WF }
def insert (m : DHashMap α β) (a : α) (b : β a) : DHashMap α β
`,a(s,l)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var de=t(ce,2);i(de,{animate:!0,children:(r,c)=>{var e=ft(),n=t(u(e),2);f(n,{get code(){return _},key:"Clamp"});var s=t(n,2);$(s,{category:"math",children:(d,l)=>{var p=mt();h(11),a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var pe=t(de,2);i(pe,{animate:!0,children:(r,c)=>{var e=vt(),n=t(u(e),4);f(n,{get code(){return _},key:"Clamp'"}),a(r,e)},$$slots:{default:!0}});var ue=t(pe,2);i(ue,{children:(r,c)=>{var e=$t(),n=t(u(e),4);v(n,{children:(d,l)=>{h();var p=m();p.nodeValue=`
def f : (x_1 : X_1) ... (x_n : X_n) (h_1 : req_1) ... (h_n : req_n) : { output // ensures output }
`,a(d,p)},$$slots:{default:!0}});var s=t(n,2);$(s,{category:"program",children:(d,l)=>{h();var p=m(`Due to proof irrelevance, the proposition arguments will have no
			overhead once the function is compiled.`);a(d,p)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var he=t(ue,2);i(he,{children:(r,c)=>{var e=gt(),n=t(u(e),4);v(n,{category:"ref",children:(s,d)=>{h();var l=m();l.nodeValue=`
structure Fin (n : Nat) where
  mk ::
  val  : Nat
  isLt : LT.lt val n
`,a(s,l)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}});var be=t(he,2);return i(be,{children:(r,c)=>{var e=xt(),n=t(u(e),2);v(n,{category:"ref",children:(s,d)=>{h();var l=m();l.nodeValue=`
def List.get {α : Type u} : (as : List α) → Fin as.length → α
  | cons a _,  ⟨0, _⟩ => a
  | cons _ as, ⟨Nat.succ i, h⟩ => get as ⟨i, Nat.le_of_succ_le_succ h⟩
`,a(s,l)},$$slots:{default:!0}}),a(r,e)},$$slots:{default:!0}}),y(se),a(fe,C),qe(z,"lectureTitle",S),Ne(ve)}export{wt as component};
