import{a as r,f as a,t as y}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as ce,f as l,a as de,c as h,s as t,r as _,n as p}from"../chunks/1v7Msf3L.js";import{b as ue}from"../chunks/CcTWKgcm.js";import{i as fe}from"../chunks/Da_Oyc2e.js";import{S as i,C as ne,N as C}from"../chunks/Dhrx1ILH.js";import{d as pe,C as d}from"../chunks/CoEJ802k.js";const ve=`import Mathlib
--- snippet Sequence
def ConvergesTo (s : ℕ → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε
--- snippet Constant Sequence
theorem convergesTo_const (a : ℝ) : ConvergesTo (fun x : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  rw [sub_self, abs_zero]
  apply εpos
--- snippet Sequence Add
theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
  (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
  ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- this line is not needed but cleans up the goal a bit.
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt
  sorry
--- snippet Sequence Const Mul
theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ)
  (cs : ConvergesTo s a) : ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring
  have acpos : 0 < |c| := abs_pos.mpr h
  sorry
--- snippet Sequence Bound
theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ}
  (cs : ConvergesTo s a) : ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1
  sorry
--- snippet Sequence Mul Zero
theorem aux {s t : ℕ → ℝ} {a : ℝ}
  (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
  ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩
  sorry
--- snippet Sequence Mul
theorem convergesTo_mul {s t : ℕ → ℝ} {a b : ℝ}
  (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
  ConvergesTo (fun n ↦ s n * t n) (a * b) := by
  have h₁ : ConvergesTo (fun n ↦ s n * (t n + -b)) 0 := by
    apply aux cs
    convert convergesTo_add ct (convergesTo_const (-b))
    ring
  have := convergesTo_add h₁ (convergesTo_mul_const b cs)
  convert convergesTo_add h₁ (convergesTo_mul_const b cs) using 1
  · ext; ring
  ring
--- snippet Convergence 2
variable {α : Type*} [LinearOrder α]
def ConvergesTo' (s : α → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε
--- snippet Filter
open Topology Filter
/-- \`Tendsto\` is the generic "limit of a function". -/
example (a : ℝ) : Tendsto (fun x : ℕ ↦ a) atTop (𝓝 a) := by
  exact tendsto_const_nhds
--- snippet TendsTo Mul
example {s t : ℕ → ℝ} {a b : ℝ}
  (hs : Tendsto s atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 b)) :
  Tendsto (fun n ↦ s n * t n) atTop (𝓝 (a * b)) := by
  sorry
--- snippet Metric Space
variable {α β γ : Type*} (F : Filter α) {m : γ → β} {n : β → α}
variable {X : Type*} [MetricSpace X] (a b c : X)
#check (dist a b : ℝ)
#check (dist_nonneg : 0 ≤ dist a b)
#check (dist_eq_zero : dist a b = 0 ↔ a = b)
#check (dist_comm a b : dist a b = dist b a)
#check (dist_triangle a b c : dist a c ≤ dist a b + dist b c)
--- snippet Convergence & Continuity
example {u : ℕ → X} {a : X} :
  Filter.Tendsto u Filter.atTop (𝓝 a) ↔
  ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε :=
  Metric.tendsto_atTop
example {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} :
  Continuous f ↔
  ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ x', dist x' x < δ → dist (f x') (f x) < ε :=
  Metric.continuous_iff
--- snippet Continuity
example {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
  (hf : Continuous f) :
  Continuous fun p : X × X ↦ dist (f p.1) (f p.2) := by continuity
--- snippet Continuity Exercise 1
example {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
  (hf : Continuous f) :
  Continuous fun p : X × X ↦ dist (f p.1) (f p.2) := sorry
--- snippet Continuity Rules
-- Constant function
example (c : ℝ) : Continuous (fun (x : ℝ) ↦ c) := by continuity
-- Identity function
example : Continuous (fun x : ℝ ↦ x) := by continuity
-- Sum of continuous functions
example {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
  Continuous (fun x ↦ f x + g x) := by continuity
-- Product of continuous functions
example {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
  Continuous (fun x ↦ f x * g x) := by continuity
--- snippet Continuity Exercise 2
example {f : ℝ → X} (hf : Continuous f) :
  Continuous fun x : ℝ ↦ f (x ^ 2 + x) := sorry
--- snippet Derivative Example
open Real Set
/-- The sin function has derivative 1 at 0. -/
example : HasDerivAt sin 1 0 := by simpa using hasDerivAt_sin 0
example (x : ℝ) : DifferentiableAt ℝ sin x :=
  (hasDerivAt_sin x).differentiableAt
example (x : ℝ) : DifferentiableOn ℝ (· ^ 2) {-x, x}ᶜ :=
  differentiableOn_pow 2
example : Differentiable ℝ exp :=
  fun x => (hasDerivAt_exp x).differentiableAt
--- snippet deriv
example {f : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt f a x) :
  deriv f x = a := h.deriv
example {f : ℝ → ℝ} {x : ℝ} (h : ¬DifferentiableAt ℝ f x) :
  deriv f x = 0 := deriv_zero_of_not_differentiableAt h
--- snippet Differentiation Rules
variable {f g : ℝ → ℝ} {x : ℝ}
-- Sum rule
example (hf : DifferentiableAt ℝ f x)
  (hg : DifferentiableAt ℝ g x) :
  deriv (f + g) x = deriv f x + deriv g x :=
  deriv_add hf hg
-- Product rule
example (hf : DifferentiableAt ℝ f x)
  (hg : DifferentiableAt ℝ g x) :
  deriv (f * g) x = deriv f x * g x + f x * deriv g x :=
  deriv_mul hf hg
-- Chain rule
example (hf : DifferentiableAt ℝ f (g x))
  (hg : DifferentiableAt ℝ g x) :
  deriv (f ∘ g) x = deriv f (g x) * deriv g x :=
  deriv_comp x hf hg
--- snippet Differentiation Example
example : deriv (fun x ↦ x + exp x) x = 1 + exp x := by
  calc deriv (fun x ↦ x + exp x) x
  _ = deriv id x + deriv exp x := by
    rw [deriv_add differentiableAt_id' differentiableAt_exp]; rfl
  _ = 1 + exp x := by
    rw [deriv_id, Real.deriv_exp]
--- snippet Differentiation Exercise
example (x : ℝ) : deriv (fun x ↦ x ^ 3 + 3 * (sin x) ^ 2 + 3) x =
                  3 * x ^ 2 + 3 * sin (2 * x) := by
  sorry
--- snippet Mean Value Theorem
example {f : ℝ → ℝ} (a b : ℝ)
  (hab : a < b) (hf : ContinuousOn f (Icc a b))
  (hf' : DifferentiableOn ℝ f (Ioo a b)) :
  ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hf hf'
--- snippet Integral Example
open Interval intervalIntegral
-- introduces \`[[a, b]]\` for the segment \`min a b\` to \`max a b\`
example (a b : ℝ) : (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 :=
  integral_id
example (a b : ℝ) (h : (0 : ℝ) ∉ [[a, b]]) :
  (∫ x in a..b, 1 / x) = Real.log (b / a) :=
  integral_one_div h
--- snippet Integrate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
         [CompleteSpace E] {f : α → E}
example (a b : ℝ) : ∫ _ : ℝ in a..b, (0 : ℝ) = 0 :=
  integral_zero
example {f : ℝ → ℝ} (a b : ℝ) (hf : ¬IntervalIntegrable f μ a b) :
  ∫ a in a..b, f a ∂μ = 0 := integral_undef hf
--- snippet Integration Rules
-- Constant rule
example (a b c : ℝ) : ∫ _ in a..b, c = (b - a) • c :=
  integral_const c
-- Sum rule
example (f g : ℝ → ℝ) (a b : ℝ)
  (hf : IntervalIntegrable f μ a b) (hg : IntervalIntegrable g μ a b) :
  ∫ x in a..b, f x + g x ∂μ = (∫ x in a..b, f x ∂μ) + ∫ x in a..b, g x ∂μ :=
  integral_add hf hg
-- Multiplication by a constant
example {f : ℝ → ℝ} (a b : ℝ) :
  ∫ x in a..b, r * f x ∂μ = r * ∫ x in a..b, f x ∂μ :=
  integral_const_mul r f
--- snippet Integration Example
example (a b : ℝ) : ∫ x in a..b, 1 + exp x = (b - a) + (exp b - exp a) := by
  calc ∫ x in a..b, 1 + exp x
  _ = (∫ x in a..b, 1) + ∫ x in a..b, exp x := by
    rw [integral_add intervalIntegrable_const intervalIntegrable_exp]
  _ = (b - a) + (exp b - exp a) := by
    rw [integral_const, integral_exp, smul_eq_mul, mul_one]
--- snippet Integration Exercise
example (a b : ℝ) : ∫ x in a..b, 4 * x ^ 3 + 3 * (cos x) + 3 =
  b ^ 4 - a ^ 4 + 3 * (sin b - sin a) + (b - a) * 3 := by
  sorry
--- snippet Fundamental Theorem
example (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
  deriv (fun u ↦ ∫ x : ℝ in a..u, f x) b = f b :=
  (integral_hasStrictDerivAt_right
    (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _)
    hf.continuousAt).hasDerivAt.deriv
example {f : ℝ → ℝ} {a b : ℝ} {f' : ℝ → ℝ}
  (h : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x)
  (h' : IntervalIntegrable f' MeasureTheory.volume a b) :
  (∫ y in a..b, f' y) = f b - f a :=
  integral_eq_sub_of_hasDerivAt h h'
`;var he=a("<h2>Convergence of Sequences</h2>"),_e=a("<h3>Sequences</h3> <ul><li>A sequence is a function <code>ℕ → X</code> where <code>X</code> is a type</li> <li>We will focus on sequences of real numbers <code>ℕ → ℝ</code>.</li></ul> <!>",1),ge=a("<h3>Constant Sequences</h3> <p>A constant sequence converges to its constant value</p> <!>",1),xe=a("<h3>Sum of Convergent Sequences</h3> <p>The sum of two convergent sequences converges to the sum of their limits</p> <!>",1),be=a("<h3>Product with a Constant Sequence</h3> <!>",1),me=a("<h3>Sequence Bound</h3> <p>Every convergent sequence is bounded</p> <!>",1),$e=a(`<h3>Convergence to Zero</h3> <p>If a sequence converges to zero, then the product of the sequence with any other sequence
			converges to zero</p> <!>`,1),ye=a("<h3>Product of Convergent Sequences</h3> <p>The product of two convergent sequences converges to the product of their limits</p> <!>",1),Ce=a("<h3>Generalize to Linear Orders</h3> <p>These results generalize to any linearly order</p> <p>Instantiate <code>α</code> with <code>ℝ</code> to obtain limits</p> <!>",1),Te=a("<h2>Filters</h2>"),Se=a("<h3>Issues with <code>ConvergesTo</code></h3> <ul><li>Covers one version of limits: as <code>x</code> approaches infinity</li> <li>What about negative infinity? Some <code>x₀</code>? Which direction?</li> <li>What about the codomain of <code>f</code>?</li> <li>Proving theorems about each is painful!</li></ul>",1),Pe=a(`Filters were popularized by N. Bourbaki. An alternative description of
			convergence is provided by <b>Nets</b>, which are equivalent to
			filters. Although nets are the direct analog of sequences, constructing
			nets sometimes requires the Axiom of Choice.`,1),qe=a('<h3>Filters</h3> <p>Filters are a unified notion to describe "large" or "eventual" elements</p> <!> <!>',1),Ie=a("<h3>Filters</h3> <ul><li><ul><li><code>Filter.atTop</code> corresponds to <code>n → +∞</code></li> <li><code>Filter.atBot</code> corresponds to <code>n → -∞</code></li> <li><code>𝓝 x</code> corresponds to <code>n → x</code></li> <li><code>𝓝[≥] x</code> and <code>𝓝[≤] x</code> correspond to right and left neighborhoods</li></ul></li></ul> <!>",1),De=a("<h3>Exercise: Product of Sequences</h3> <p>Reprove that the product of two convergent sequences converges to the product of their limits</p> <!>",1),Ae=a(`<h3>Convergence and Continuity</h3> <ul><li>We can define convergence and continuity in terms of distances for <code>ℝ</code> (or metric
				spaces in general)</li></ul> <!>`,1),ke=a("<h3>Continuity Rules</h3> <p>Since proving continuity is ubiquitous, there is a <code>continuity</code> tactic</p> <!>",1),Me=a("<h3>Continuity Exercise</h3> <ul><li>Try the <code>continuity</code> tactic, then use <code>continuous.add</code>, <code>continuous_pow</code> and <code>continuous_id</code> to prove this by hand</li></ul> <!>",1),we=a("<h2>Differentiation</h2>"),Ee=a("<h3>Differentiability</h3> <p>We can specify the derivative of a function at a point, on an interval, or everywhere.</p> <!>",1),Ne=a("<h3><code>deriv</code> Function</h3> <ul><li>Computes the derivative of a function at a point</li> <li>Defined for any function <code>f : ℝ → ℝ</code></li> <li>Does not require Differentiability assumptions</li></ul> <!>",1),Fe=a("<h3>Differentiation Rules</h3> <!>",1),Xe=a("<h3>Differentiation Example & Exercise</h3> <!> <p>Prove the following differentiation example using the rules from the previous slide</p> <!>",1),Re=a("<h3>General Mean Value Theorem</h3> <!>",1),ze=a("<h2>Integration</h2>"),Be=a("The integral symbol's shortcut is <code>\\integral</code>.",1),Ye=a("<h3>Integration</h3> <p>We can integrate over an interval or in general any Banach space</p> <!> <!>",1),We=a("<h3>Integrability</h3> <p>Integration involves integrability, which is defined in terms of measure theory.</p> <!> <!>",1),Oe=a("<h3><code>integral</code> Function</h3> <ul><li>Computes the integral of a function</li> <li>Defined for any function <code>f : ℝ → ℝ</code></li> <li>Does not require Integrable assumptions</li></ul> <!>",1),Ve=a("<h3>Integration Rules</h3> <!>",1),He=a("<h3>Example</h3> <!>",1),Ge=a("<h3>Exercise</h3> <!>",1),Le=a("<h3>Fundamental Theorem of Calculus</h3> <!>",1),Ze=a('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!></section>',1);function tn(te,T){ce(T,!1);const S="Proof Montage: Analysis",c=pe(ve);var oe={lectureTitle:S};fe();var P=Ze(),x=l(P),re=h(x);re.textContent="Proof Montage: Analysis",_(x);var b=t(x,2),q=h(b);i(q,{children:(n,s)=>{var e=he();r(n,e)},$$slots:{default:!0}});var I=t(q,2);i(I,{children:(n,s)=>{var e=_e(),o=t(l(e),4);d(o,{get code(){return c},key:"Sequence"}),r(n,e)},$$slots:{default:!0}});var D=t(I,2);i(D,{children:(n,s)=>{var e=ge(),o=t(l(e),4);d(o,{get code(){return c},key:"Constant Sequence"}),r(n,e)},$$slots:{default:!0}});var A=t(D,2);i(A,{children:(n,s)=>{var e=xe(),o=t(l(e),4);d(o,{get code(){return c},key:"Sequence Add"}),r(n,e)},$$slots:{default:!0}});var k=t(A,2);i(k,{children:(n,s)=>{var e=be(),o=t(l(e),2);d(o,{get code(){return c},key:"Sequence Const Mul"}),r(n,e)},$$slots:{default:!0}});var M=t(k,2);i(M,{children:(n,s)=>{var e=me(),o=t(l(e),4);d(o,{get code(){return c},key:"Sequence Bound"}),r(n,e)},$$slots:{default:!0}});var w=t(M,2);i(w,{children:(n,s)=>{var e=$e(),o=t(l(e),4);d(o,{get code(){return c},key:"Sequence Mul Zero"}),r(n,e)},$$slots:{default:!0}});var E=t(w,2);i(E,{children:(n,s)=>{var e=ye(),o=t(l(e),4);d(o,{get code(){return c},key:"Sequence Mul"}),r(n,e)},$$slots:{default:!0}});var ae=t(E,2);i(ae,{children:(n,s)=>{var e=Ce(),o=t(l(e),6);d(o,{get code(){return c},key:"Convergence 2"}),r(n,e)},$$slots:{default:!0}}),_(b);var m=t(b,2),N=h(m);i(N,{children:(n,s)=>{var e=Te();r(n,e)},$$slots:{default:!0}});var F=t(N,2);i(F,{children:(n,s)=>{var e=Se();p(2),r(n,e)},$$slots:{default:!0}});var X=t(F,2);i(X,{animate:!0,children:(n,s)=>{var e=qe(),o=t(l(e),4);ne(o,{category:"ref",children:(f,g)=>{p();var u=y();u.nodeValue=`
structure Filter (α : Type*) where
  sets : Set (Set α)
  univ_sets : Set.univ ∈ sets
  sets_of_superset {x y} : x ∈ sets → x ⊆ y → y ∈ sets
  inter_sets {x y} : x ∈ sets → y ∈ sets → x ∩ y ∈ sets
`,r(f,u)},$$slots:{default:!0}});var v=t(o,2);C(v,{category:"math",children:(f,g)=>{p();var u=Pe();p(2),r(f,u)},$$slots:{default:!0}}),r(n,e)},$$slots:{default:!0}});var R=t(X,2);i(R,{animate:!0,children:(n,s)=>{var e=Ie(),o=t(l(e),4);d(o,{get code(){return c},key:"Filter"}),r(n,e)},$$slots:{default:!0}});var z=t(R,2);i(z,{children:(n,s)=>{var e=De(),o=t(l(e),4);d(o,{get code(){return c},key:"TendsTo Mul"}),r(n,e)},$$slots:{default:!0}});var B=t(z,2);i(B,{children:(n,s)=>{var e=Ae(),o=t(l(e),4);d(o,{get code(){return c},key:"Convergence & Continuity"}),r(n,e)},$$slots:{default:!0}});var Y=t(B,2);i(Y,{children:(n,s)=>{var e=ke(),o=t(l(e),4);d(o,{get code(){return c},key:"Continuity Rules"}),r(n,e)},$$slots:{default:!0}});var ie=t(Y,2);i(ie,{children:(n,s)=>{var e=Me(),o=t(l(e),4);d(o,{get code(){return c},key:"Continuity Exercise 2"}),r(n,e)},$$slots:{default:!0}}),_(m);var $=t(m,2),W=h($);i(W,{children:(n,s)=>{var e=we();r(n,e)},$$slots:{default:!0}});var O=t(W,2);i(O,{children:(n,s)=>{var e=Ee(),o=t(l(e),4);d(o,{get code(){return c},key:"Derivative Example"}),r(n,e)},$$slots:{default:!0}});var V=t(O,2);i(V,{children:(n,s)=>{var e=Ne(),o=t(l(e),4);d(o,{get code(){return c},key:"deriv"}),r(n,e)},$$slots:{default:!0}});var H=t(V,2);i(H,{children:(n,s)=>{var e=Fe(),o=t(l(e),2);d(o,{get code(){return c},key:"Differentiation Rules",lines:"2-6|7-11|12-16"}),r(n,e)},$$slots:{default:!0}});var G=t(H,2);i(G,{children:(n,s)=>{var e=Xe(),o=t(l(e),2);d(o,{get code(){return c},key:"Differentiation Example"});var v=t(o,4);d(v,{get code(){return c},key:"Differentiation Exercise"}),r(n,e)},$$slots:{default:!0}});var se=t(G,2);i(se,{children:(n,s)=>{var e=Re(),o=t(l(e),2);d(o,{get code(){return c},key:"Mean Value Theorem"}),r(n,e)},$$slots:{default:!0}}),_($);var L=t($,2),Z=h(L);i(Z,{children:(n,s)=>{var e=ze();r(n,e)},$$slots:{default:!0}});var j=t(Z,2);i(j,{children:(n,s)=>{var e=Ye(),o=t(l(e),4);d(o,{get code(){return c},key:"Integral Example"});var v=t(o,2);C(v,{category:"math",children:(f,g)=>{p();var u=Be();p(2),r(f,u)},$$slots:{default:!0}}),r(n,e)},$$slots:{default:!0}});var J=t(j,2);i(J,{children:(n,s)=>{var e=We(),o=t(l(e),4);ne(o,{category:"ref",children:(f,g)=>{p();var u=y();u.nodeValue=`
def Integrable {α} {_ : MeasurableSpace α} (f : α → ε)
    (μ : Measure α := by volume_tac) : Prop :=
  AEStronglyMeasurable f μ ∧ HasFiniteIntegral f μ
`,r(f,u)},$$slots:{default:!0}});var v=t(o,2);C(v,{category:"math",children:(f,g)=>{p();var u=y(`An integral is defined in terms of a measure. In the case of reals its
			the Lebesgue measure.`);r(f,u)},$$slots:{default:!0}}),r(n,e)},$$slots:{default:!0}});var K=t(J,2);i(K,{children:(n,s)=>{var e=Oe(),o=t(l(e),4);d(o,{get code(){return c},key:"Integrate"}),r(n,e)},$$slots:{default:!0}});var Q=t(K,2);i(Q,{children:(n,s)=>{var e=Ve(),o=t(l(e),2);d(o,{get code(){return c},key:"Integration Rules",lines:"1-3|4-8|9-12"}),r(n,e)},$$slots:{default:!0}});var U=t(Q,2);i(U,{children:(n,s)=>{var e=He(),o=t(l(e),2);d(o,{get code(){return c},key:"Integration Example"}),r(n,e)},$$slots:{default:!0}});var ee=t(U,2);i(ee,{children:(n,s)=>{var e=Ge(),o=t(l(e),2);d(o,{get code(){return c},key:"Integration Exercise"}),r(n,e)},$$slots:{default:!0}});var le=t(ee,2);return i(le,{children:(n,s)=>{var e=Le(),o=t(l(e),2);d(o,{get code(){return c},key:"Fundamental Theorem"}),r(n,e)},$$slots:{default:!0}}),_(L),r(te,P),ue(T,"lectureTitle",S),de(oe)}export{tn as component};
