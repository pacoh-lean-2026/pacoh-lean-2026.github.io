import Mathlib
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
/-- `Tendsto` is the generic "limit of a function". -/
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
-- introduces `[[a, b]]` for the segment `min a b` to `max a b`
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
