module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeWallOccupation

/-! # Measurable comparisons on the independent midpoint fiber -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

/-- A favorable midpoint bin dominates any candidate of a small section.
The section measure gives an additional factor in the normalized bound. -/
theorem lintegral_indicator_weight_le_of_favorable_bin_smallSection
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure X)
    [IsFiniteMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (mS : MeasurableSet S) {J : Set Y} (mJ : MeasurableSet J)
    {W : X × Y → ℝ≥0∞} (mW : Measurable W) {B A : ℝ≥0∞}
    (h : ∀ᵐ x ∂ρ, ν (Prod.mk x ⁻¹' S) ≤ A ∧
      ∀ y, (x,y) ∈ S → ∀ z ∈ J, B*W (x,y) ≤ W (x,z)) :
    (B*ν J)*(∫⁻ z in S, W z ∂ρ.prod ν) ≤ A*(∫⁻ z, W z ∂ρ.prod ν) := by
  have mI := mW.indicator mS
  have mF : Measurable (fun z ↦ (B*ν J)*S.indicator W z) := measurable_const.mul mI
  rw [← lintegral_indicator mS,← lintegral_const_mul _ mI,lintegral_prod _ mF.aemeasurable,
    ← lintegral_const_mul _ mW,lintegral_prod (fun z ↦ A*W z) (measurable_const.mul mW).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  let C := Prod.mk x ⁻¹' S
  let Wₓ (y : Y) := W (x,y)
  have mC : MeasurableSet C := measurable_prodMk_left mS
  have mWₓ : Measurable Wₓ := mW.comp measurable_prodMk_left
  have hF (y : Y) : S.indicator W (x,y) = C.indicator Wₓ y := by
    by_cases hy : y ∈ C
    · rw [indicator_of_mem hy,indicator_of_mem (show (x,y) ∈ S from hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show (x,y) ∉ S from hy)]
  simp_rw [hF]
  rw [lintegral_const_mul _ (mWₓ.indicator mC),lintegral_indicator mC,
    lintegral_const_mul _ mWₓ]
  calc
    _ = ∫⁻ y in C, (B*ν J)*Wₓ y ∂ν := by rw [lintegral_const_mul _ mWₓ]
    _ ≤ ∫⁻ _ in C, (∫⁻ z, Wₓ z ∂ν) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem mC (μ := ν)] with y hy
      rw [show B*ν J*Wₓ y = (B*Wₓ y)*ν J by ac_rfl,← setLIntegral_const]
      refine (lintegral_mono_ae (g := Wₓ) ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [ae_restrict_mem mJ (μ := ν)] with z hz
      exact hx.2 y hy z hz
    _ ≤ A*(∫⁻ z, Wₓ z ∂ν) := by
      rw [setLIntegral_const,mul_comm]
      exact mul_le_mul' hx.1 le_rfl

/-- The Gaussian interval estimate in a form invariant under translation
of the test interval. -/
theorem gaussianReal_Icc_le_length (m : ℝ) {v : ℝ≥0} (hv : 0 < v) (a b : ℝ) :
    gaussianReal m v (Icc a b) ≤ ENNReal.ofReal (((√(2*π*(v:ℝ)))⁻¹)*(b-a)) := by
  rw [gaussianReal_apply _ hv.ne']
  have hD : ∀ x, gaussianPDF m v x ≤ ENNReal.ofReal ((√(2*π*(v:ℝ)))⁻¹) := by
    intro x
    unfold gaussianPDF
    rw [gaussianPDFReal_def]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_of_le_one_right (inv_nonneg.mpr (sqrt_nonneg _))
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  refine (lintegral_mono hD).trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,← ENNReal.ofReal_mul]
  exact inv_nonneg.mpr (sqrt_nonneg _)

end HalfSpaceKPZ
