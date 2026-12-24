import{a,f as n,t as pe}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as he,f as l,a as me,c as v,s as o,r as _,n as m}from"../chunks/1v7Msf3L.js";import{b as ue}from"../chunks/CcTWKgcm.js";import{i as ve}from"../chunks/Da_Oyc2e.js";import{S as i,N as f,C as _e}from"../chunks/Dhrx1ILH.js";/* empty css                */import{d as $e,C as p}from"../chunks/CoEJ802k.js";const fe=`import Mathlib

--- snippet Rewrite 1
example (h1 : a = b) (h2 : b = c) : a = c := by
  rewrite [h1, h2]
  rfl

example (h1 : a = b) (h2 : b = c) : a = c :=
  Eq.mpr (congrArg (fun x => x = c) h1)
 (Eq.mpr (congrArg (fun x => x = c) h2)
 (Eq.refl c))
--- snippet Rewrite 2
example (x y : ℕ) : x * (y * z) = x * (z * y) := by
  rewrite [Nat.mul_comm y z]
  rfl
--- snippet Rewrite 3
example (x : ℤ) : x + (-x) = 0 := by
  rewrite [← Int.add_zero (-x), Int.add_neg_cancel_left]
  rfl
--- end
section
--- snippet Calc
variable (a b c d e : ℕ)
variable (h1 : a = b)
variable (h2 : b = c + 1)
variable (h3 : c = d)
variable (h4 : e = 1 + d)

example : a = e := by
  calc
    a = b      := h1
    _ = c + 1  := h2
    _ = d + 1  := congrArg Nat.succ h3
    _ = 1 + d  := Nat.add_comm d 1
    _ = e      := Eq.symm h4
--- end
end
--- snippet Calc-Induction
theorem mystery (n m : Nat) : (n ≤ n + m) := by
  induction n
  case zero =>
    apply Nat.zero_le
  case succ n h =>
    calc
      n + 1 ≤ (n + m) + 1 := Nat.succ_le_succ h
      _     = n + (m + 1) := by apply Nat.add_assoc
      _     = n + (1 + m) := by rw [Nat.add_comm m 1]
      _     = (n + 1) + m := Eq.symm $ Nat.add_assoc n 1 m
--- snippet Congr
example (x y : ℕ) (f : ℕ → ℕ) : f (x + y + 1) = f (y + x + 1) := by
  congr 2
  apply Nat.add_comm
--- snippet Calc-rewrite exercise
example (x y z : ℕ) : (x + y) * (z + y) = y * (z + y) + z * x + y * x := sorry
--- end

section

variable (x y z : ℤ)
--- snippet Conv
example (f : ℤ → ℤ) : f (x + y * z) = f (x + z * y) := by
  conv =>
    lhs
    arg 1
    rhs
    rewrite [Int.mul_comm]
--- snippet Conv Pattern Match
example (f : ℤ → ℤ) : f (x + y * z) = f (x + z * y) := by
  conv =>
    pattern y * z
    rewrite [Int.mul_comm]
--- snippet Conv Intro
example : (∀ (a : ℤ), a * x = a * y) ↔ (∀ (b : ℤ), b * y = b * x) := by
  conv =>
    lhs
    intro
    rw [eq_comm]
--- snippet Conv Tactic
example (g : ℤ → ℤ → ℤ)
        (h₁ : ∀ x, x ≠ 0 → g x x = 1)
        (h₂ : x ≠ 0)
        : g x x + x = 1 + x := by
  conv =>
    lhs
    arg 1
    rw [h₁]
    . skip
    . tactic => exact h₂
--- end
end

--- snippet Simp 1
example {f f' : Nat → Nat}
  (h1 : ∀ x, f (f x) = f x)
  (h2 : ∀ x, f' x = f x) :
    f' (f' (f' x)) = f' x := by
  -- rw [h2, h2, h2, h1, h1]
  simp [h2, h1]
--- snippet Simp 2
example : 0 * n + (0 + n) = n := by simp
--- snippet Simp 3
example {p : Prop}
  (h1 : y = 0 → x = 0) (h2 : p → 0 = y) (h3 : p) : x = 0 := by
  simp [h1, h2, h3]
--- snippet Simp 4
example {p : α → Prop} (h : p x) : p x = True := by simp [h]
example {p : α → Prop} (h : p x ∧ ¬p y) : p x = True := by simp [h]
example {p : α → Prop} (h : p a ↔ p b) : p a = p b := by simp [h]
--- snippet Simp 5
example (xs : List Nat) : xs.map (fun n => n + 1) = xs.map (fun n => 1 + n) := by
  simp [Nat.add_comm]
--- snippet wildcard simp
example (u w x y z : Nat) (h₁ : x = y + z) (h₂ : w = u + x)
        : w = z + y + u := by
  simp [*, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
--- snippet simp at
example (x y : Nat) (h : x + 0 = 4 + y - 4) : x = (y + 123 - 123) := by
  simp at h ⊢
  assumption
--- snippet simpa
example (x y : Nat) (h : x + 0 = 4 + y - 4) : x = (y + 123 - 123) := by
  simpa using h
--- snippet simp_all 1
example {m n : Nat} (h1 : n + m = m) (h2 : m = n) : n + n = n := by
  -- simp [h2] at h1; simp [h1]
  simp_all
--- snippet simp_all 2
open Classical in
example {p : α → Prop} {f : α → α} :
  (p x → f x = y) → (if p x then f x else y) = y := by
  simp_all
--- snippet loop
example (x y : Nat) : x + y + z = z + (x + y) := by
  simp [Nat.add_comm x y, ← Nat.add_comm]
--- snippet Parallel Combinator
example (x y : ℕ) : 0 < x → 0 < y → 0 < x * y := by
  intro hx hy
  apply Nat.zero_lt_of_ne_zero
  have := Nat.ne_zero_iff_zero_lt.mpr hx
  have := Nat.ne_zero_iff_zero_lt.mpr hy
  simp
  constructor <;> intro <;> contradiction
--- snippet Try Combinator
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor <;> (try constructor) <;> assumption
`;var ye=n("<h2>Rewrite</h2>"),ge=n("<h3><code>rewrite</code> tactic</h3> <p>The rewrite tactic generates a chain of equalities using <code>Eq.mpr</code></p> <!>",1),xe=n("The <code>ℕ</code> (<code>\\N</code>) symbol is available after importing <code>Mathlib</code>.",1),be=n("<h3><code>rewrite</code> tactic</h3> <!> <!>",1),we=n("<h3><code>rewrite</code> tactic</h3> <!>",1),Pe=n("<h3>Exercise</h3> <p>What proof term did <code>rewrite</code> generate? Check it with <code>#print</code>. How would you write the proof?</p>",1),Ce=n("<h3><code>rewrite</code> tactic</h3> <ul><li><code>rewrite [e]</code> applies an identity <code>e</code> to the target</li> <li><code>rewrite [←e]</code> applies it in the opposite direction.</li> <li><code>rewrite [e1, e2, e3]</code> executes its operands in order</li> <li><code>rewrite [e] at *</code> executes the rewrite on all local context hypotheses</li> <li><code>rewrite [e] at [...]</code> executes the rewrite on some local context hypotheses</li> <li><code>rw</code> is <code>rewrite</code> but it tries to close the goal with <code>rfl</code></li></ul>",1),ke=n("<h2>Congruence Tactics</h2>"),ze=n("<h3><code>calc</code> tactic</h3> <p>Allows for chaining of transitive binary operators (implemented by <code>class Trans</code>)</p> <!>",1),Ne=n("<h3><code>calc</code> tactic</h3> <!>",1),Te=n(`Removing the depth or changing it to <code>3</code> makes the goal
			unprovable. This is a common theme for tactics.`,1),qe=n(`<h3><code>congr</code> tactic</h3> <p>Eliminate parts of the target which are equal. The argument controls
		the congruence depth.</p> <!> <!>`,1),Se=n("<h3>Exercise</h3> <p>What proof term did <code>calc</code> or <code>congr</code> generate?</p>",1),Ee=n("<h3>Exercise</h3> <!>",1),Ie=n("<h2>Conversion Tactic Mode</h2>"),Re=n(`<code>conv</code> will attempt to close goals with <code>rfl</code> at
			the end.`,1),Me=n("<h3><code>conv</code> tactic</h3> <!> <!>",1),Ae=n("This can also be written as <code>conv in y * z =></code>.",1),We=n("<h3>Pattern Matching</h3> <!> <!>",1),Le=n("<h3>Intro</h3> <p>Use <code>intro</code> to drop into a $\\forall$ binder</p> <!>",1),Ue=n("<h3>Tactics inside Conversion</h3> <p>In a <code>conv</code> block, normal tactics must be executed with <code>tactic =></code></p> <!>",1),He=n("<h2>Simp Tactics</h2>"),Ve=n("<h3><code>simp</code> tactic</h3> <p><code>simp</code> is a supercharged <code>rw</code></p> <ul><li>exhaustively applies all given equations</li></ul> <!>",1),je=n("<h3><code>simp</code> tactic</h3> <p><code>simp</code> is a supercharged <code>rw</code></p> <ul><li>exhaustively applies all given equations</li> <li>... including all theorems marked with <code>@[simp]</code></li></ul> <!> <!>",1),Be=n("<h3><code>simp</code> tactic</h3> <p><code>simp</code> is a supercharged <code>rw</code></p> <ul><li>exhaustively applies all given equations</li> <li>... including all theorems marked with <code>@[simp]</code></li> <li>... recursively solving hypotheses</li></ul> <!>",1),De=n("<h3><code>simp</code> tactic</h3> <p><code>simp</code> is a supercharged <code>rw</code></p> <ul><li>exhaustively applies all given equations</li> <li>... including all theorems marked with <code>@[simp]</code></li> <li>... recursively solving hypotheses</li> <li>... processing theorems not yet in equation form</li></ul> <!>",1),Fe=n("<h3><code>simp</code> tactic</h3> <p><code>simp</code> is a supercharged <code>rw</code></p> <ul><li>exhaustively applies all given equations</li> <li>... including all theorems marked with <code>@[simp]</code></li> <li>... recursively solving hypotheses</li> <li>... processing theorems not yet in equation form</li> <li>... rewriting open terms</li></ul> <!>",1),Ge=n("<h3><code>simp</code> tactic</h3> <p><code>simp</code> is a supercharged <code>rw</code></p> <ul><li>exhaustively applies all given equations</li> <li>... including all theorems marked with <code>@[simp]</code></li> <li>... recursively solving hypotheses</li> <li>... processing theorems not yet in equation form</li> <li>... rewriting open terms</li> <li>... and finally tries to close goals with <code>True.intro</code></li></ul>",1),Je=n("<code>simp [*]</code> uses all hypotheses in the local context.",1),Ke=n("<h3>Wildcard <code>simp</code></h3> <!> <!>",1),Oe=n("<code>⊢</code> indicates the target. <code>simp at *</code> executes <code>simp</code> on everything.",1),Qe=n("<h3><code>simp at</code></h3> <!> <!>",1),Xe=n("<h3><code>simpa</code></h3> <p><code>simpa</code> is <code>simp</code> but for finishing a proof with <code>assumption</code></p> <!>",1),Ye=n("<h3><code>simp_all</code> tactic</h3> <p><code>simp_all</code> is a supercharged <code>simp</code></p> <ul><li>iteratively simplies all current hypotheses and the goal up to a fixpoint <!></li></ul>",1),Ze=n("<h3><code>simp_all</code> tactic</h3> <p><code>simp_all</code> is a supercharged <code>simp</code></p> <ul><li>iteratively simplies all current hypotheses and the goal up to a fixpoint <!></li> <li>includes propositions it finds on the way <!></li></ul>",1),eo=n(`<h3>Notes about <code>simp</code></h3> <ul><li>Improperly defined <code>simp</code> lemmas could cause infinite loops <!></li> <li>Use <code>simp only [h]</code> to
			restrict <code>simp</code></li> <li>Limit the scope of <code>simp</code> with <code>simp at</code> to
			reduce the blast radius of <code>simp</code></li></ul>`,1),oo=n(`The simplifier uses auxiliary lemmas defined in <code>SimpLemmas.lean</code>. These lemmas consist of more basic lemmas
			along with type annotations to aid the simplifier.`,1),to=n("<h3>Exercise</h3> <p>What proof terms did <code>simp</code> generate? Can you think of shorter proofs?</p> <!>",1),ro=n("<h2>Tactic Combinators</h2>"),ao=n(`<h3>Parallel Combinator</h3> <p><code>&lt;;&gt;</code> applies the second tactic to all resulting goals
		from the first tactic</p> <!>`,1),no=n("<h3>Try Combinator</h3> <p><code>try</code> attempts a tactic and leaves the goal unchanged if it fails.</p> <!>",1),io=n('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!></section>',1);function _o(re,P){he(P,!1);const C="Rewrite, Simp, and Tactic Combinators",c=$e(fe);var ae={lectureTitle:C};ve();var k=io(),y=l(k),ne=v(y);ne.textContent="Rewrite, Simp, and Tactic Combinators",_(y);var g=o(y,2),z=v(g);i(z,{children:(t,s)=>{var e=ye();a(t,e)},$$slots:{default:!0}});var N=o(z,2);i(N,{animate:!0,children:(t,s)=>{var e=ge(),r=o(l(e),4);p(r,{get code(){return c},key:"Rewrite 1"}),a(t,e)},$$slots:{default:!0}});var T=o(N,2);i(T,{animate:!0,children:(t,s)=>{var e=be(),r=o(l(e),2);p(r,{get code(){return c},key:"Rewrite 2"});var d=o(r,2);f(d,{category:"math",children:(h,$)=>{m();var u=xe();m(6),a(h,u)},$$slots:{default:!0}}),a(t,e)},$$slots:{default:!0}});var q=o(T,2);i(q,{animate:!0,children:(t,s)=>{var e=we(),r=o(l(e),2);p(r,{get code(){return c},key:"Rewrite 3"}),a(t,e)},$$slots:{default:!0}});var S=o(q,2);i(S,{children:(t,s)=>{var e=Pe();m(2),a(t,e)},$$slots:{default:!0}});var ie=o(S,2);i(ie,{animate:!0,children:(t,s)=>{var e=Ce();m(2),a(t,e)},$$slots:{default:!0}}),_(g);var x=o(g,2),E=v(x);i(E,{children:(t,s)=>{var e=ke();a(t,e)},$$slots:{default:!0}});var I=o(E,2);i(I,{animate:!0,children:(t,s)=>{var e=ze(),r=o(l(e),4);p(r,{get code(){return c},key:"Calc"}),a(t,e)},$$slots:{default:!0}});var R=o(I,2);i(R,{animate:!0,children:(t,s)=>{var e=Ne(),r=o(l(e),2);p(r,{get code(){return c},key:"Calc-Induction"}),a(t,e)},$$slots:{default:!0}});var M=o(R,2);i(M,{children:(t,s)=>{var e=qe(),r=o(l(e),4);p(r,{get code(){return c},key:"Congr"});var d=o(r,2);f(d,{category:"math",children:(h,$)=>{m();var u=Te();m(2),a(h,u)},$$slots:{default:!0}}),a(t,e)},$$slots:{default:!0}});var A=o(M,2);i(A,{children:(t,s)=>{var e=Se();m(2),a(t,e)},$$slots:{default:!0}});var se=o(A,2);i(se,{children:(t,s)=>{var e=Ee(),r=o(l(e),2);p(r,{get code(){return c},key:"Calc-rewrite exercise"}),a(t,e)},$$slots:{default:!0}}),_(x);var b=o(x,2),W=v(b);i(W,{children:(t,s)=>{var e=Ie();a(t,e)},$$slots:{default:!0}});var L=o(W,2);i(L,{children:(t,s)=>{var e=Me(),r=o(l(e),2);p(r,{get code(){return c},key:"Conv"});var d=o(r,2);f(d,{category:"math",children:(h,$)=>{var u=Re();m(3),a(h,u)},$$slots:{default:!0}}),a(t,e)},$$slots:{default:!0}});var U=o(L,2);i(U,{children:(t,s)=>{var e=We(),r=o(l(e),2);p(r,{get code(){return c},key:"Conv Pattern Match"});var d=o(r,2);f(d,{category:"math",children:(h,$)=>{m();var u=Ae();m(2),a(h,u)},$$slots:{default:!0}}),a(t,e)},$$slots:{default:!0}});var H=o(U,2);i(H,{children:(t,s)=>{var e=Le(),r=o(l(e),4);p(r,{get code(){return c},key:"Conv Intro"}),a(t,e)},$$slots:{default:!0}});var le=o(H,2);i(le,{children:(t,s)=>{var e=Ue(),r=o(l(e),4);p(r,{get code(){return c},key:"Conv Tactic"}),a(t,e)},$$slots:{default:!0}}),_(b);var w=o(b,2),V=v(w);i(V,{children:(t,s)=>{var e=He();a(t,e)},$$slots:{default:!0}});var j=o(V,2);i(j,{children:(t,s)=>{var e=Ve(),r=o(l(e),6);p(r,{get code(){return c},key:"Simp 1"}),a(t,e)},$$slots:{default:!0}});var B=o(j,2);i(B,{children:(t,s)=>{var e=je(),r=o(l(e),6);_e(r,{category:"ref",children:(h,$)=>{m();var u=pe();u.nodeValue=`
			@[simp] theorem zero_add : 0 + n = n := ...
			@[simp] theorem zero_mul : 0 * n = 0 := ...
			`,a(h,u)},$$slots:{default:!0}});var d=o(r,2);p(d,{get code(){return c},key:"Simp 2"}),a(t,e)},$$slots:{default:!0}});var D=o(B,2);i(D,{children:(t,s)=>{var e=Be(),r=o(l(e),6);p(r,{get code(){return c},key:"Simp 3"}),a(t,e)},$$slots:{default:!0}});var F=o(D,2);i(F,{children:(t,s)=>{var e=De(),r=o(l(e),6);p(r,{get code(){return c},key:"Simp 4"}),a(t,e)},$$slots:{default:!0}});var G=o(F,2);i(G,{children:(t,s)=>{var e=Fe(),r=o(l(e),6);p(r,{get code(){return c},key:"Simp 5"}),a(t,e)},$$slots:{default:!0}});var J=o(G,2);i(J,{children:(t,s)=>{var e=Ge();m(4),a(t,e)},$$slots:{default:!0}});var K=o(J,2);i(K,{children:(t,s)=>{var e=Ke(),r=o(l(e),2);p(r,{get code(){return c},key:"wildcard simp"});var d=o(r,2);f(d,{category:"math",children:(h,$)=>{var u=Je();m(),a(h,u)},$$slots:{default:!0}}),a(t,e)},$$slots:{default:!0}});var O=o(K,2);i(O,{children:(t,s)=>{var e=Qe(),r=o(l(e),2);p(r,{get code(){return c},key:"simp at"});var d=o(r,2);f(d,{category:"math",children:(h,$)=>{var u=Oe();m(5),a(h,u)},$$slots:{default:!0}}),a(t,e)},$$slots:{default:!0}});var Q=o(O,2);i(Q,{children:(t,s)=>{var e=Xe(),r=o(l(e),4);p(r,{get code(){return c},key:"simpa"}),a(t,e)},$$slots:{default:!0}});var X=o(Q,2);i(X,{children:(t,s)=>{var e=Ye(),r=o(l(e),4),d=v(r),h=o(v(d));p(h,{get code(){return c},key:"simp_all 1"}),_(d),_(r),a(t,e)},$$slots:{default:!0}});var Y=o(X,2);i(Y,{children:(t,s)=>{var e=Ze(),r=o(l(e),4),d=v(r),h=o(v(d));p(h,{get code(){return c},key:"simp_all 1"}),_(d);var $=o(d,2),u=o(v($));p(u,{get code(){return c},key:"simp_all 2"}),_($),_(r),a(t,e)},$$slots:{default:!0}});var Z=o(Y,2);i(Z,{children:(t,s)=>{var e=eo(),r=o(l(e),2),d=v(r),h=o(v(d),3);p(h,{get code(){return c},key:"loop"}),_(d),m(4),_(r),a(t,e)},$$slots:{default:!0}});var ce=o(Z,2);i(ce,{children:(t,s)=>{var e=to(),r=o(l(e),4);f(r,{category:"program",children:(d,h)=>{m();var $=oo();m(2),a(d,$)},$$slots:{default:!0}}),a(t,e)},$$slots:{default:!0}}),_(w);var ee=o(w,2),oe=v(ee);i(oe,{children:(t,s)=>{var e=ro();a(t,e)},$$slots:{default:!0}});var te=o(oe,2);i(te,{children:(t,s)=>{var e=ao(),r=o(l(e),4);p(r,{get code(){return c},key:"Parallel Combinator"}),a(t,e)},$$slots:{default:!0}});var de=o(te,2);return i(de,{children:(t,s)=>{var e=no(),r=o(l(e),4);p(r,{get code(){return c},key:"Try Combinator"}),a(t,e)},$$slots:{default:!0}}),_(ee),a(re,k),ue(P,"lectureTitle",C),me(ae)}export{_o as component};
