import{a as r,f as a,t as m}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as ae,f as u,a as se,c as x,s as t,r as g,n as h}from"../chunks/1v7Msf3L.js";import{b as ce}from"../chunks/CcTWKgcm.js";import{i as ie}from"../chunks/Da_Oyc2e.js";import{S as i,C as f,N as _}from"../chunks/Dhrx1ILH.js";/* empty css                */import{d as de,C as $}from"../chunks/CoEJ802k.js";const le=`--- snippet Exists.intro
example : ∃ x : Nat, x * 2 = 10 :=
  Exists.intro 5 rfl -- Can also be ⟨5, rfl⟩
--- snippet Exists.elim
example (p q : Nat → Prop) (h : ∃ x, p x ∧ q x) : ∃ x, q x :=
  h.elim λ x ⟨_hp, hq⟩ => ⟨x, hq⟩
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

--- snippet Unfold
def invert (x : Nat) : Nat :=
  if x = 0 then 1 else 0
example : invert 1 = 0 := by
  unfold invert
  rfl
--- snippet Recursive Increment
def recinc (x : Nat) : Nat :=
  if x = 0 then
    1
  else
    1 + recinc (x - 1)
--- snippet Proof of Recursive Increment
example (x : Nat) : recinc x = x + 1 := by
  unfold recinc
  induction x
  rfl
  rename_i n hi
  have : n + 1 ≠ 0 := by
    intro
    contradiction
  have hn : (if n + 1 = 0 then 1 else 1 + recinc (n + 1 - 1)) = _
    := if_neg ‹n + 1 ≠ 0›
  apply Eq.trans hn
  unfold recinc
  simp [hn]
  have hz := congrArg (1 + · = n + 1 + 1) hi
  apply hz.mpr
  rewrite [Nat.add_comm 1 (n + 1)]
  rfl
--- end
`;var ue=a("<h2>Existential Quantifiers</h2>"),pe=a("<h3><code>Exists</code></h3> <!>",1),he=a("Use <code>\\ex</code> to type $\\exists$.",1),ve=a("<h3><code>Exists.intro</code></h3> <!> <!>",1),$e=a("<h3><code>Exists.elim</code></h3> <!>",1),_e=a("<code>⟨_hp, hq⟩</code> deconstructs the witness to <code>p x ∧ q x</code>.",1),me=a(`<h3>$\\exists$-Elimination</h3> <!> <!> <aside class="notes">The binder x is the name given to the witness in the condition. It does
			not have to be called x.</aside>`,1),fe=a(`Unlike <code>Subtype</code>, <code>Exists</code> is not constructive.
			Therefore a function extracting its witness is <code>noncomputable</code>.`,1),xe=a("<h3>Choice</h3> <p>A special function extracts the witness of <code>Exists</code></p> <!> <!>",1),ge=a(`A witness can be extracted out of an instance of <code>Inhabited</code>, but not <code>Nonempty</code>. <code>class
			inductive</code> uses an <code>inductive</code> type to back the type
			class as opposed to a <code>structure</code> type.`,1),ye=a("<h3><code>Inhabited</code> and <code>Nonempty</code></h3> <!> <!>",1),Ne=a("<h2>Structure and Inductives</h2>"),L=a("<h3><code>constructor</code> tactic</h3> <!>",1),Pe=a(`The <b>focus</b> operator <code>·</code> (can also be written as just a
			period) is not necessary.`,1),be=a("<h3><code>cases</code> tactic</h3> <p>Deconstructs a hypothesis of inductive type</p> <!> <!>",1),ze=a(`<code>case =&gt;</code> focuses on one goal with the option
			of renaming auto-generated variables.`,1),Ie=a(`<h3>Hygiene</h3> <p>A hygenic proof does not rely on automatically generated variable
		names.</p> <!> <!>`,1),W=a("<h3><code>induction</code> tactic</h3> <!>",1),Ee=a("<h3><code>decide</code> tactic</h3> <p>Concludes a goal by computation if it is possible.</p> <!>",1),Ce=a(`<code>suffices</code> replaces the main goal by another goal (here
			being <code>0 > 0</code>) if you can show that the latter implies the
			former.`,1),ke=a("<h3>Example: Neq</h3> <p>Reminder: $\\neg p$ is equivalent to $p \\to \\False$</p> <!> <!>",1),we=a("<h3>Induction on Negation</h3> <!>",1),qe=a("<h3>Motive of an Induction</h3> <p>Induction is implemented via a <b>recursor</b></p> <!>",1),Se=a(`<h3>Custom Motive</h3> <p>The <code>induction</code> tactic guesses a motive by default. In this
		case it guesses <code>λ z => z ≤ z + z</code></p> <!>`,1),Te=a("<h3>Custom Motive</h3> <!> <!>",1),Re=a(`<code>induction ... using ...</code> uses an alternative recursor for
			the induction.`,1),je=a("<h3>Strong Induction</h3> <!> <!>",1),Ae=a("<h2>Correctness</h2>"),Ue=a("<h3><code>unfold</code> tactic</h3> <!> <!>",1),X=a("<h3>Recursive Program</h3> <!>",1),Ve=a('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!></section>',1);function Ge(Z,b){ae(b,!1);const z="Tactics and Existential Quantifier",v=de(le);var ee={lectureTitle:z};ie();var I=Ve(),y=u(I),te=x(y);te.textContent="Tactics and Existential Quantifier",g(y);var N=t(y,2),E=x(N);i(E,{children:(o,d)=>{var e=ue();r(o,e)},$$slots:{default:!0}});var C=t(E,2);i(C,{children:(o,d)=>{var e=pe(),n=t(u(e),2);f(n,{category:"ref",children:(c,s)=>{h();var p=m();p.nodeValue=`
inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p
`,r(c,p)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var k=t(C,2);i(k,{children:(o,d)=>{var e=ve(),n=t(u(e),2);$(n,{get code(){return v},key:"Exists.intro"});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{h();var l=he();h(2),r(s,l)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var w=t(k,2);i(w,{children:(o,d)=>{var e=$e(),n=t(u(e),2);f(n,{category:"ref",children:(c,s)=>{h();var p=m();p.nodeValue=`
theorem Exists.elim {α : Sort u} {p : α → Prop} {b : Prop}
   (h₁ : Exists (fun x => p x)) (h₂ : ∀ (a : α), p a → b) : b :=
  match h₁ with
  | intro a h => h₂ a h
`,r(c,p)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var q=t(w,2);i(q,{children:(o,d)=>{var e=me(),n=t(u(e),2);$(n,{get code(){return v},key:"Exists.elim"});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{var l=_e();h(3),r(s,l)},$$slots:{default:!0}}),h(2),r(o,e)},$$slots:{default:!0}});var S=t(q,2);i(S,{children:(o,d)=>{var e=xe(),n=t(u(e),4);f(n,{category:"ref",children:(s,p)=>{h();var l=m();l.nodeValue=`
noncomputable def Classical.choose {α : Sort u} {p : α → Prop} (h : ∃ x, p x) : α
`,r(s,l)},$$slots:{default:!0}});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{h();var l=fe();h(6),r(s,l)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var ne=t(S,2);i(ne,{children:(o,d)=>{var e=ye(),n=t(u(e),2);f(n,{category:"ref",children:(s,p)=>{h();var l=m(`class inductive Nonempty (α : Sort u) : Prop where
  | intro (val : α) : Nonempty α
class Inhabited (α : Sort u) where
  default : α`);r(s,l)},$$slots:{default:!0}});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{h();var l=ge();h(10),r(s,l)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}}),g(N);var P=t(N,2),T=x(P);i(T,{children:(o,d)=>{var e=Ne();r(o,e)},$$slots:{default:!0}});var R=t(T,2);i(R,{animate:!0,children:(o,d)=>{var e=L(),n=t(u(e),2);$(n,{get code(){return v},key:"Constructor"}),r(o,e)},$$slots:{default:!0}});var j=t(R,2);i(j,{animate:!0,children:(o,d)=>{var e=L(),n=t(u(e),2);$(n,{get code(){return v},key:"Constructor'"}),r(o,e)},$$slots:{default:!0}});var A=t(j,2);i(A,{children:(o,d)=>{var e=be(),n=t(u(e),4);$(n,{get code(){return v},key:"Cases"});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{h();var l=Pe();h(4),r(s,l)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var U=t(A,2);i(U,{children:(o,d)=>{var e=Ie(),n=t(u(e),4);$(n,{get code(){return v},key:"Hygiene"});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{var l=ze();h(),r(s,l)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var V=t(U,2);i(V,{animate:!0,children:(o,d)=>{var e=W(),n=t(u(e),2);$(n,{get code(){return v},key:"Induction"}),r(o,e)},$$slots:{default:!0}});var D=t(V,2);i(D,{animate:!0,children:(o,d)=>{var e=W(),n=t(u(e),2);$(n,{get code(){return v},key:"Induction'"}),r(o,e)},$$slots:{default:!0}});var H=t(D,2);i(H,{children:(o,d)=>{var e=Ee(),n=t(u(e),4);$(n,{get code(){return v},key:"Decide"}),r(o,e)},$$slots:{default:!0}});var M=t(H,2);i(M,{children:(o,d)=>{var e=ke(),n=t(u(e),4);$(n,{get code(){return v},key:"Neq"});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{var l=Ce();h(3),r(s,l)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var O=t(M,2);i(O,{children:(o,d)=>{var e=we(),n=t(u(e),2);$(n,{get code(){return v},key:"Induction on negation"}),r(o,e)},$$slots:{default:!0}});var Q=t(O,2);i(Q,{children:(o,d)=>{var e=qe(),n=t(u(e),4);f(n,{category:"ref",children:(c,s)=>{h();var p=m();p.nodeValue=`
Nat.recOn.{u}
  {motive : Nat → Sort u}
  (t : Nat) -- The "major"
  (zero : motive Nat.zero)
  (succ : (n : Nat) → motive n → motive n.succ) :
  motive t
`,r(c,p)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var F=t(Q,2);i(F,{children:(o,d)=>{var e=Se(),n=t(u(e),4);$(n,{get code(){return v},key:"Custom motive"}),r(o,e)},$$slots:{default:!0}});var Y=t(F,2);i(Y,{children:(o,d)=>{var e=Te(),n=t(u(e),2);$(n,{get code(){return v},key:"Induction motive"});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{h();var l=m(`You can force induction to pick another motive by changing the current
			goal. This is useful for e.g. strong induction.`);r(s,l)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var oe=t(Y,2);i(oe,{children:(o,d)=>{var e=je(),n=t(u(e),2);$(n,{get code(){return v},key:"Strong Induction"});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{var l=Re();h(),r(s,l)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}}),g(P);var B=t(P,2),G=x(B);i(G,{children:(o,d)=>{var e=Ae();r(o,e)},$$slots:{default:!0}});var J=t(G,2);i(J,{children:(o,d)=>{var e=Ue(),n=t(u(e),2);$(n,{get code(){return v},key:"Unfold"});var c=t(n,2);_(c,{category:"math",children:(s,p)=>{h();var l=m("This proof would be correct even without the unfold tactic.");r(s,l)},$$slots:{default:!0}}),r(o,e)},$$slots:{default:!0}});var K=t(J,2);i(K,{animate:!0,children:(o,d)=>{var e=X(),n=t(u(e),2);$(n,{get code(){return v},key:"Recursive Increment"}),r(o,e)},$$slots:{default:!0}});var re=t(K,2);return i(re,{animate:!0,children:(o,d)=>{var e=X(),n=t(u(e),2);$(n,{get code(){return v},key:"Proof of Recursive Increment"}),r(o,e)},$$slots:{default:!0}}),g(B),r(Z,I),ce(b,"lectureTitle",z),se(ee)}export{Ge as component};
