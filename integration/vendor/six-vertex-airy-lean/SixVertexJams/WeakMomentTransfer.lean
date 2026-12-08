import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Transferring continuous moments under weak convergence

A uniform second moment bounds the error made by truncating the first
moment. The second moment bound also passes to every weak limit.
-/

namespace SixVertexJams

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

/-- A nonnegative function with finite second moment is integrable under a finite law. -/
theorem integrable_of_lintegral_sq_lt_top {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Measurable f)
    (h₀ : ∀ x, 0 ≤ f x) (hSq : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) < ∞) :
    Integrable f ν := by
  have hSqI : Integrable (fun x => f x ^ 2) ν := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg (f x))]
  apply ((integrable_const (1 : ℝ)).add hSqI).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h₀ x)]
    change f x ≤ 1 + f x ^ 2
    nlinarith only [sq_nonneg (f x - 1 / 2)]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private def nonnegContinuousTruncation (f : X → ℝ) (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    {R : ℝ} (hR : 0 ≤ R) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (f x) R) (hf.min continuous_const) R
    (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h₀ x) hR)]; exact min_le_right _ _)

private theorem continuous_truncated_integral_tendsto {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {f : X → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ x, min (f x) R ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, min (f x) R ∂(μ : Measure X))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (nonnegContinuousTruncation f hf h₀ hR)

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
private theorem integrable_truncation {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun x => min (f x) R) ν := by
  apply (integrable_const R).mono' (hf.min measurable_const).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h₀ x) hR)]
    exact min_le_right _ _

/-- A nonnegative continuous moment bound passes to the weak limit. -/
theorem lintegral_weakLimit_le {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {f : X → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (f x) ∂(μs n : Measure X)) ≤ ENNReal.ofReal B) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) ≤ ENNReal.ofReal B := by
  have hTrunc (R : ℕ) : (∫⁻ x, ENNReal.ofReal (min (f x) (R : ℝ)) ∂(μ : Measure X)) ≤
      ENNReal.ofReal B := by
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have hT := continuous_truncated_integral_tendsto hμ hf h₀ hR
    let g := fun x => min (f x) (R : ℝ)
    have hg : ∀ x, 0 ≤ g x := fun x => le_min (h₀ x) hR
    have hgI (ν : ProbabilityMeasure X) : Integrable g (ν : Measure X) :=
      integrable_truncation hf.measurable h₀ hR
    have h' : ∀ᶠ n in atTop, (∫ x, g x ∂(μs n : Measure X)) ≤ B := h.mono fun n hn => by
      have hl : (∫⁻ x, ENNReal.ofReal (g x) ∂(μs n : Measure X)) ≤ ENNReal.ofReal B :=
        (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hn
      rw [← ofReal_integral_eq_lintegral_ofReal (hgI (μs n)) (Eventually.of_forall hg)] at hl
      exact ENNReal.ofReal_le_ofReal_iff hB |>.mp hl
    rw [← ofReal_integral_eq_lintegral_ofReal (hgI μ) (Eventually.of_forall hg)]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto hT h')
  let g (n : ℕ) (x : X) := ENNReal.ofReal (min (f x) (n : ℝ))
  have hgM (n : ℕ) : Measurable (g n) :=
    ENNReal.measurable_ofReal.comp (hf.measurable.min measurable_const)
  have hgMono : Monotone g := fun n m h x => ENNReal.ofReal_le_ofReal
    (min_le_min le_rfl (Nat.cast_le.mpr h))
  have hg (x : X) : (⨆ n : ℕ, g n x) = ENNReal.ofReal (f x) := by
    apply le_antisymm (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (f x)
    have h := le_iSup (fun n : ℕ => g n x) n
    simpa only [g, min_eq_left hn] using h
  calc
    _ = ∫⁻ x, ⨆ n : ℕ, g n x ∂(μ : Measure X) := lintegral_congr fun x => (hg x).symm
    _ = ⨆ n : ℕ, ∫⁻ x, g n x ∂(μ : Measure X) := lintegral_iSup hgM hgMono
    _ ≤ _ := iSup_le hTrunc

/-- Weak convergence and a uniform second moment imply convergence of the
first moment of a nonnegative continuous function. -/
theorem tendsto_integral_of_weak_of_secondMoment {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {f : X → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μs n : Measure X)) ≤ ENNReal.ofReal B) :
    Tendsto (fun n => ∫ x, f x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have hLim := lintegral_weakLimit_le hμ (hf.pow 2) (fun x => sq_nonneg (f x)) hB h
  have hErr (ν : ProbabilityMeasure X) (hν : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(ν : Measure X)) ≤
      ENNReal.ofReal B) {R : ℝ} (hR : 0 < R) :
      |(∫ x, f x ∂(ν : Measure X)) - ∫ x, min (f x) R ∂(ν : Measure X)| ≤ B / R := by
    have hSqI : Integrable (fun x => f x ^ 2) (ν : Measure X) := by
      refine ⟨(hf.pow 2).measurable.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg (f x))]
      exact hν.trans_lt ENNReal.ofReal_lt_top
    have hSq : (∫ x, f x ^ 2 ∂(ν : Measure X)) ≤ B := by
      rw [← ofReal_integral_eq_lintegral_ofReal hSqI (Eventually.of_forall fun x => sq_nonneg (f x))] at hν
      exact ENNReal.ofReal_le_ofReal_iff hB |>.mp hν
    have hI := integrable_of_lintegral_sq_lt_top hf.measurable h₀ (hν.trans_lt ENNReal.ofReal_lt_top)
    have hRInt := integrable_truncation (ν := (ν : Measure X)) hf.measurable h₀ hR.le
    rw [← integral_sub hI hRInt, abs_of_nonneg (integral_nonneg fun x => sub_nonneg.mpr (min_le_left _ _))]
    calc
      _ ≤ ∫ x, f x ^ 2 / R ∂(ν : Measure X) := by
        apply integral_mono (hI.sub hRInt) (hSqI.div_const R)
        intro x
        change f x - min (f x) R ≤ f x ^ 2 / R
        by_cases hx : f x ≤ R
        · rw [min_eq_left hx, sub_self]; positivity
        · rw [min_eq_right (le_of_not_ge hx)]
          apply (le_div_iff₀ hR).mpr
          nlinarith only [sq_nonneg R, mul_nonneg (h₀ x) (sub_nonneg.mpr (le_of_not_ge hx))]
      _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right hSq hR.le
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let R := (4 * B + 1) / ε
  have hR : 0 < R := div_pos (by positivity) hε
  have hSmall : B / R < ε / 4 := by
    apply (div_lt_iff₀ hR).mpr
    dsimp only [R]
    field_simp
    linarith
  have hT := Metric.tendsto_nhds.mp (continuous_truncated_integral_tendsto hμ hf h₀ hR.le) (ε / 2) (by positivity)
  filter_upwards [h, hT] with n hn hnT
  rw [Real.dist_eq] at hnT ⊢
  let A := ∫ x, f x ∂(μs n : Measure X)
  let B₁ := ∫ x, min (f x) R ∂(μs n : Measure X)
  let C := ∫ x, min (f x) R ∂(μ : Measure X)
  let D := ∫ x, f x ∂(μ : Measure X)
  change |A - D| < ε
  change |B₁ - C| < ε / 2 at hnT
  have hSum : |A - D| ≤ |A - B₁| + |B₁ - C| + |D - C| := by
    rw [show A - D = (A - B₁ + (B₁ - C)) + -(D - C) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add_right (abs_add_le _ _) _)
  exact hSum.trans_lt (by linarith only [hErr (μs n) hn hR, hErr μ hLim hR, hnT, hSmall])

end

end SixVertexJams
