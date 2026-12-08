import SixVertexJams.ContinuumProbe
import SixVertexJams.WeakMomentTransfer
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Continuity of the probe restricted to a compact interval

The supremum on a compact interval is Lipschitz in the uniform norm.
This gives convergence of the truncated probe under weak convergence
of the two path laws, with a second moment bound to control the integral.
-/

namespace SixVertexJams.Probe

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

private theorem bddAbove_range_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) : BddAbove (range f) :=
  (isCompact_range f.continuous).bddAbove

theorem lipschitzWith_compactSup {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] : LipschitzWith 1 (fun f : C(X, ℝ) => ⨆ x, f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [abs_le]
  have hfg x : dist (f x) (g x) ≤ dist f g :=
    (ContinuousMap.dist_le dist_nonneg).mp le_rfl x
  constructor
  · have hh : (⨆ x, g x) ≤ (⨆ x, f x) + dist f g := by
      apply ciSup_le
      intro x
      have h₁ := le_ciSup (bddAbove_range_continuousMap f) x
      have h₂ := (abs_le.mp (Real.dist_eq (f x) (g x) ▸ hfg x)).1
      linarith
    linarith
  · have hh : (⨆ x, f x) ≤ (⨆ x, g x) + dist f g := by
      apply ciSup_le
      intro x
      have h₁ := le_ciSup (bddAbove_range_continuousMap g) x
      have h₂ := (abs_le.mp (Real.dist_eq (f x) (g x) ▸ hfg x)).2
      linarith
    linarith

def continuumProbeHeight (r : ℝ) (z : ContinuousPath × ContinuousPath) : ContinuousPath :=
  ⟨fun t => z.1 t + Real.sqrt 2 * z.2 t - 2 * r * max (-t) 0, by fun_prop⟩

private theorem continuous_continuumProbeHeight (r : ℝ) : Continuous (continuumProbeHeight r) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (ContinuousPath × ContinuousPath) × ℝ =>
    z.1.1 z.2 + Real.sqrt 2 * z.1.2 z.2 - 2 * r * max (-z.2) 0
  fun_prop

/-- The real integrand of the normalized Brownian probe over a fixed window. -/
def continuumProbeWindowValue (r T : ℝ) (z : ContinuousPath × ContinuousPath) : ℝ :=
  Real.exp (-(r ^ 3) / 3 + r * ⨆ t : Icc (-T) T, continuumProbeHeight r z t)

theorem continuous_continuumProbeWindowValue (r : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (continuumProbeWindowValue r T) := by
  letI : Nonempty (Icc (-T) T) := ⟨⟨0, by constructor <;> linarith⟩⟩
  have h := lipschitzWith_compactSup.continuous.comp
    ((ContinuousMap.continuous_restrict (Icc (-T) T)).comp (continuous_continuumProbeHeight r))
  exact Real.continuous_exp.comp (continuous_const.add (continuous_const.mul h))

theorem continuumProbeWindowValue_nonneg (r T : ℝ) (z : ContinuousPath × ContinuousPath) :
    0 ≤ continuumProbeWindowValue r T z := Real.exp_nonneg _

theorem ofReal_continuumProbeWindowValue (r : ℝ) (hr : 0 ≤ r) {T : ℝ} (hT : 0 ≤ T)
    (f B : ContinuousPath) : ENNReal.ofReal (continuumProbeWindowValue r T (f, B)) =
      ENNReal.ofReal (Real.exp (-r ^ 3 / 3)) * truncatedContinuumProbeSup r T f B := by
  let g := continuumProbeHeight r (f, B)
  let I := Icc (-T) T
  have hI : I.Nonempty := ⟨0, by constructor <;> linarith⟩
  letI : Nonempty I := hI.to_subtype
  obtain ⟨t, ht, hMax⟩ := isCompact_Icc.exists_isMaxOn hI g.continuous.continuousOn
  have htMax := isMaxOn_iff.mp hMax
  have hSup : (⨆ x : I, g x) = g t :=
    le_antisymm (ciSup_le fun x => htMax x x.prop)
      (le_ciSup (bddAbove_range_continuousMap (g.restrict I)) (⟨t, ht⟩ : I))
  have hAt : truncatedContinuumProbeSup r T f B = continuumProbeAt r f B t := by
    rw [truncatedContinuumProbeSup_eq _ hT]
    refine le_antisymm (iSup_le fun x => ?_)
      (le_iSup (fun x : I => continuumProbeAt r f B x) (⟨t, ht⟩ : I))
    exact ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htMax x x.prop) hr))
  rw [continuumProbeWindowValue, hSup, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _), hAt]
  rfl

theorem lintegral_continuumProbeWindowValue (r : ℝ) (hr : 0 ≤ r)
    {T : ℝ} (hT : 0 ≤ T) (μ ν : Measure ContinuousPath) [SFinite μ] [SFinite ν] :
    (∫⁻ z, ENNReal.ofReal (continuumProbeWindowValue r T z) ∂(μ.prod ν)) =
      ∫⁻ f, truncatedContinuumProbe ν r T f ∂μ := by
  have hf : Measurable (fun z : ContinuousPath × ContinuousPath =>
      ENNReal.ofReal (continuumProbeWindowValue r T z)) :=
    ENNReal.measurable_ofReal.comp (continuous_continuumProbeWindowValue r hT).measurable
  let F (z : ContinuousPath × ContinuousPath) := ENNReal.ofReal (continuumProbeWindowValue r T z)
  change (∫⁻ z, F z ∂(μ.prod ν)) = _
  calc
    _ = ∫⁻ f, ∫⁻ B, F (f, B) ∂ν ∂μ := lintegral_prod F (μ := μ) (ν := ν) hf.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro f
      have hm : Measurable (truncatedContinuumProbeSup r T f) :=
        Measurable.of_uncurry_left (f := truncatedContinuumProbeSup r T)
          (measurable_truncatedContinuumProbeSup r T)
      unfold F truncatedContinuumProbe
      simp_rw [ofReal_continuumProbeWindowValue r hr hT]
      exact lintegral_const_mul _ hm

/-- The expectation of the normalized probe over a compact interval
passes to limits of independent pairs of weakly converging path laws. -/
theorem tendsto_integral_continuumProbeWindowValue (r : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {μs νs : ℕ → ProbabilityMeasure ContinuousPath}
    {μ ν : ProbabilityMeasure ContinuousPath} (hμ : Tendsto μs atTop (𝓝 μ))
    (hν : Tendsto νs atTop (𝓝 ν)) {M : ℝ} (hM : 0 ≤ M)
    (hSq : ∀ᶠ n in atTop, (∫⁻ z, ENNReal.ofReal (continuumProbeWindowValue r T z ^ 2)
      ∂(μs n : Measure ContinuousPath).prod (νs n)) ≤ ENNReal.ofReal M) :
    Tendsto (fun n => ∫ z, continuumProbeWindowValue r T z
      ∂(μs n : Measure ContinuousPath).prod (νs n)) atTop
      (𝓝 (∫ z, continuumProbeWindowValue r T z ∂(μ : Measure ContinuousPath).prod ν)) := by
  have hp : Tendsto (fun n => (μs n).prod (νs n)) atTop (𝓝 (μ.prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds hν)
  exact tendsto_integral_of_weak_of_secondMoment hp
    (continuous_continuumProbeWindowValue r hT) (continuumProbeWindowValue_nonneg r T) hM hSq

end

end SixVertexJams.Probe
