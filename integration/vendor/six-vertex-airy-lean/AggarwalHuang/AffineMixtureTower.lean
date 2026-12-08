import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The conditional expectation step in Section 20.1

An exterior-measurable random variable is asymptotically independent of a
resampled observation whose conditional expectations converge to constants.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

private theorem integrable_test_comp {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : X →ᵇ ℝ) {Z : Ω → X} (hZ : Measurable Z) :
    Integrable (fun z => f (Z z)) μ :=
  (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hZ).aestronglyMeasurable
    (Eventually.of_forall fun z => f.norm_coe_le_norm (Z z))

/-- The tower property with a moving exterior-measurable test. -/
theorem tendsto_integral_mul_of_condExp_L1
    {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℕ → MeasurableSpace Ω} (hs : ∀ n, s n ≤ (inferInstance : MeasurableSpace Ω))
    {Xn : ℕ → Ω → X} {Yn : ℕ → Ω → Y} {Xlim : Ω → X} {Ylim : Ω → Y}
    (hXn : ∀ n, Measurable (Xn n)) (hYn : ∀ n, Measurable[s n] (Yn n))
    (hXlim : ∀ᵐ z ∂μ, Tendsto (fun n => Xn n z) atTop (𝓝 (Xlim z)))
    (hYlim : ∀ᵐ z ∂μ, Tendsto (fun n => Yn n z) atTop (𝓝 (Ylim z)))
    (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ) (c : ℝ)
    (hc : Tendsto (fun n => ∫ z, ‖μ[(fun x => f (Xn n x)) | s n] z - c‖ ∂μ)
      atTop (𝓝 0)) :
    (∫ z, f (Xlim z) * g (Ylim z) ∂μ) = c * (∫ z, g (Ylim z) ∂μ) := by
  let Fn (n : ℕ) (z : Ω) := f (Xn n z)
  let Gn (n : ℕ) (z : Ω) := g (Yn n z)
  let Hn (n : ℕ) := μ[Fn n | s n]
  have hF (n : ℕ) : Integrable (Fn n) μ := integrable_test_comp f (hXn n)
  have hGs (n : ℕ) : StronglyMeasurable[s n] (Gn n) :=
    (g.continuous.measurable.comp (hYn n)).stronglyMeasurable
  have hGa (n : ℕ) : AEStronglyMeasurable (Gn n) μ :=
    ((hGs n).mono (hs n)).aestronglyMeasurable
  have hG (n : ℕ) (z : Ω) : ‖Gn n z‖ ≤ ‖g‖ := g.norm_coe_le_norm (Yn n z)
  have hTower (n : ℕ) :
      (∫ z, Fn n z * Gn n z ∂μ) = ∫ z, Hn n z * Gn n z ∂μ := by
    letI := isFiniteMeasure_trim (μ := μ) (hs n)
    have hFG : Integrable (fun z => Fn n z * Gn n z) μ := by
      simpa only [mul_comm] using (hF n).bdd_mul (hGa n) (Eventually.of_forall (hG n))
    have hEq := condExp_mul_of_stronglyMeasurable_right (m := s n) (hGs n) hFG (hF n)
    exact (integral_condExp (hs n)).symm.trans (integral_congr_ae hEq)
  have hProdLimit : Tendsto (fun n => ∫ z, Fn n z * Gn n z ∂μ) atTop
      (𝓝 (∫ z, f (Xlim z) * g (Ylim z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ * ‖g‖)
      (fun n => (hF n).aestronglyMeasurable.mul (hGa n)) (integrable_const _) ?_ ?_
    · exact fun n => Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul (f.norm_coe_le_norm (Xn n z)) (hG n z) (norm_nonneg _) (norm_nonneg _)
    · filter_upwards [hXlim, hYlim] with z hz hw
      exact ((f.continuous.tendsto _).comp hz).mul ((g.continuous.tendsto _).comp hw)
  have hGlim : Tendsto (fun n => c * (∫ z, Gn n z ∂μ)) atTop
      (𝓝 (c * (∫ z, g (Ylim z) ∂μ))) := by
    apply Tendsto.const_mul
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      hGa (integrable_const _) (fun n => Eventually.of_forall (hG n))
      (hYlim.mono fun _ hz => (g.continuous.tendsto _).comp hz)
  have hBound (n : ℕ) :
      ‖(∫ z, Fn n z * Gn n z ∂μ) - c * (∫ z, Gn n z ∂μ)‖ ≤
        ‖g‖ * (∫ z, ‖Hn n z - c‖ ∂μ) := by
    have hH : Integrable (Hn n) μ := integrable_condExp
    have hHG : Integrable (fun z => Hn n z * Gn n z) μ := by
      simpa only [mul_comm] using hH.bdd_mul (hGa n) (Eventually.of_forall (hG n))
    have hcG : Integrable (fun z => c * Gn n z) μ := by
      simpa only [mul_comm] using (integrable_const c).bdd_mul (hGa n)
        (Eventually.of_forall (hG n))
    rw [hTower, ← integral_const_mul, ← integral_sub hHG hcG]
    simp_rw [← sub_mul]
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le
    · exact ((hH.sub (integrable_const c)).norm).const_mul ‖g‖
    · exact Eventually.of_forall fun z => by
        rw [norm_mul, mul_comm ‖g‖]
        exact mul_le_mul_of_nonneg_left (hG n z) (norm_nonneg _)
  have hZero := squeeze_zero (fun _ => norm_nonneg _) hBound (by
    simpa using hc.const_mul ‖g‖)
  have hDiff := (hProdLimit.sub hGlim).norm
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact tendsto_nhds_unique hDiff hZero

private noncomputable def realClosedApprox {X : Type*} [TopologicalSpace X]
    [HasOuterApproxClosed X] {C : Set X} (hC : IsClosed C) (n : ℕ) : X →ᵇ ℝ :=
  ⟨⟨fun x => (hC.apprSeq n x).toReal, NNReal.continuous_coe.comp (hC.apprSeq n).continuous⟩,
    (hC.apprSeq n).map_bounded'⟩

private theorem norm_realClosedApprox_le_one {X : Type*} [TopologicalSpace X]
    [HasOuterApproxClosed X] {C : Set X} (hC : IsClosed C) (n : ℕ) (x : X) :
    ‖realClosedApprox hC n x‖ ≤ 1 := by
  change |(hC.apprSeq n x : ℝ)| ≤ 1
  rw [abs_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n x

private theorem tendsto_realClosedApprox {X : Type*} [TopologicalSpace X]
    [HasOuterApproxClosed X] {C : Set X} (hC : IsClosed C) (x : X) :
    Tendsto (fun n => realClosedApprox hC n x) atTop (𝓝 (C.indicator (fun _ => 1) x)) := by
  classical
  have h := tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hC) x
  convert (NNReal.continuous_coe.tendsto _).comp h using 2
  · rfl
  · by_cases hx : x ∈ C <;> simp [hx]

private theorem tendsto_integral_mul_closedApprox
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [HasOuterApproxClosed X] [HasOuterApproxClosed Y]
    (μ : Measure (X × Y)) [IsFiniteMeasure μ]
    {C : Set X} {D : Set Y} (hC : IsClosed C) (hD : IsClosed D) :
    Tendsto (fun n => ∫ z, realClosedApprox hC n z.1 * realClosedApprox hD n z.2 ∂μ) atTop
      (𝓝 (μ.real (C ×ˢ D))) := by
  have hIndicator : (∫ z, (C ×ˢ D).indicator (fun _ => (1 : ℝ)) z ∂μ) =
      μ.real (C ×ˢ D) := by
    rw [integral_indicator (hC.measurableSet.prod hD.measurableSet)]
    simp
  rw [← hIndicator]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (((realClosedApprox hC n).continuous.measurable.comp measurable_fst).mul
      ((realClosedApprox hD n).continuous.measurable.comp measurable_snd)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [norm_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (norm_realClosedApprox_le_one hC n z.1)
      (norm_realClosedApprox_le_one hD n z.2) (norm_nonneg _) zero_le_one
  · convert (tendsto_realClosedApprox hC z.1).mul (tendsto_realClosedApprox hD z.2) using 2
    by_cases h1 : z.1 ∈ C <;> by_cases h2 : z.2 ∈ D <;> simp [h1, h2]

/-- Bounded-continuous product tests determine a finite joint measure. -/
theorem measure_eq_of_integral_mul_tests
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [HasOuterApproxClosed X] [HasOuterApproxClosed Y]
    {μ ν : Measure (X × Y)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ),
      (∫ z, f z.1 * g z.2 ∂μ) = ∫ z, f z.1 * g z.2 ∂ν) :
    μ = ν := by
  let C : Set (Set X) := {s | IsClosed s}
  let D : Set (Set Y) := {s | IsClosed s}
  have hC : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace X) := by
    rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
  have hD : MeasurableSpace.generateFrom D = (inferInstance : MeasurableSpace Y) := by
    rw [BorelSpace.measurable_eq (α := Y), borel_eq_generateFrom_isClosed]
  have hSpanC : IsCountablySpanning C :=
    ⟨fun _ => univ, fun _ => isClosed_univ, iUnion_const _⟩
  have hSpanD : IsCountablySpanning D :=
    ⟨fun _ => univ, fun _ => isClosed_univ, iUnion_const _⟩
  have hEq (s : Set X) (t : Set Y) (hs : IsClosed s) (ht : IsClosed t) :
      μ (s ×ˢ t) = ν (s ×ˢ t) := by
    have hμ := tendsto_integral_mul_closedApprox μ hs ht
    have hν := tendsto_integral_mul_closedApprox ν hs ht
    simp_rw [h (realClosedApprox hs _) (realClosedApprox ht _)] at hμ
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (tendsto_nhds_unique hμ hν)
  apply ext_of_generate_finite _ (generateFrom_eq_prod hC hD hSpanC hSpanD).symm
    (isPiSystem_isClosed.prod isPiSystem_isClosed)
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact hEq s t hs ht
  · simpa using hEq univ univ isClosed_univ isClosed_univ

end AggarwalHuang
