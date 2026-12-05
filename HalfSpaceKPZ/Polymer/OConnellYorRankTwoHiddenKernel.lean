module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoCarrier
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoHiddenWeight
public import HalfSpaceKPZ.Probability.WeightedProductSections
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The normalized hidden-coordinate kernel for the rank-two Toda link -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem integrable_oyRankTwoHiddenWeight (x : ℝ) : Integrable (oyRankTwoHiddenWeight x) := by
  have m : AEStronglyMeasurable (oyRankTwoHiddenWeight x) volume := by
    unfold oyRankTwoHiddenWeight oyRankTwoHiddenRight oyRankTwoHiddenLeft
    fun_prop
  have hLeft : IntegrableOn (oyRankTwoHiddenWeight x) (Iic 0) := by
    apply ((integrableOn_exp_Iic 0).const_mul (exp x)).mono' m.restrict
    exact (ae_restrict_mem measurableSet_Iic).mono fun v hv ↦ by
      have hv' : v ≤ 0 := hv
      unfold oyRankTwoHiddenWeight oyRankTwoHiddenRight oyRankTwoHiddenLeft
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add]
      apply exp_le_exp.mpr
      have h := add_one_le_exp (-v-x)
      have hp := exp_nonneg (v-x)
      linarith
  have hRight : IntegrableOn (oyRankTwoHiddenWeight x) (Ioi 0) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul (exp x)).mono' m.restrict
    exact ae_of_all _ fun v ↦ by
      unfold oyRankTwoHiddenWeight oyRankTwoHiddenRight oyRankTwoHiddenLeft
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add]
      apply exp_le_exp.mpr
      have h := add_one_le_exp (v-x)
      have hp := exp_nonneg (-v-x)
      linarith
  have h := hLeft.union hRight
  rwa [Iic_union_Ioi,integrableOn_univ] at h

@[expose] def oyRankTwoHiddenENNWeight (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (oyRankTwoHiddenWeight p.1 p.2)

private theorem measurable_oyRankTwoHiddenENNWeight : Measurable oyRankTwoHiddenENNWeight := by
  unfold oyRankTwoHiddenENNWeight oyRankTwoHiddenWeight oyRankTwoHiddenRight oyRankTwoHiddenLeft
  fun_prop

/-- The normalized Givental density of the unobserved driving gap at a
specified visible gap. -/
@[expose] def oyRankTwoHiddenKernel : Kernel ℝ ℝ := normalizedWeightedSectionKernel volume oyRankTwoHiddenENNWeight

theorem isMarkovKernel_oyRankTwoHiddenKernel : IsMarkovKernel oyRankTwoHiddenKernel := by
  constructor
  intro x
  constructor
  rw [oyRankTwoHiddenKernel,normalizedWeightedSectionKernel_apply _ measurable_oyRankTwoHiddenENNWeight,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have m : Measurable (fun y ↦ oyRankTwoHiddenENNWeight (x,y)) :=
    measurable_oyRankTwoHiddenENNWeight.comp measurable_prodMk_left
  rw [lintegral_const_mul _ m]
  have hNonneg : 0 ≤ᵐ[volume] oyRankTwoHiddenWeight x := ae_of_all _ fun _ ↦ (exp_pos _).le
  have hFinite : ∫⁻ y, oyRankTwoHiddenENNWeight (x,y) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal hNonneg).mp (integrable_oyRankTwoHiddenWeight x).hasFiniteIntegral).ne
  have hPos : 0 < ∫⁻ y, oyRankTwoHiddenENNWeight (x,y) := by
    rw [lintegral_pos_iff_support m]
    have hSupport : Function.support (fun y ↦ oyRankTwoHiddenENNWeight (x,y)) = univ := by
      ext y
      exact ⟨fun _ ↦ mem_univ _,fun _ ↦ (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'⟩
    rw [hSupport,Real.volume_univ]
    exact ENNReal.zero_lt_top
  exact ENNReal.inv_mul_cancel hPos.ne' hFinite

/-- The ground-state normalization of the hidden coordinate. -/
@[expose] def oyRankTwoHiddenGroundState (x : ℝ) : ℝ := ∫ y, oyRankTwoHiddenWeight x y

theorem oyRankTwoHiddenGroundState_pos (x : ℝ) : 0 < oyRankTwoHiddenGroundState x := by
  have hNonneg : 0 ≤ᵐ[volume] oyRankTwoHiddenWeight x := ae_of_all _ fun _ ↦ (exp_pos _).le
  unfold oyRankTwoHiddenGroundState
  rw [integral_pos_iff_support_of_nonneg_ae hNonneg (integrable_oyRankTwoHiddenWeight x)]
  have hSupport : Function.support (oyRankTwoHiddenWeight x) = univ := by
    ext y
    exact ⟨fun _ ↦ mem_univ _,fun _ ↦ (exp_pos _).ne'⟩
  rw [hSupport,Real.volume_univ]
  exact ENNReal.zero_lt_top

theorem oyRankTwoHiddenKernel_real_apply (x : ℝ) {S : Set ℝ} (mS : MeasurableSet S) :
    (oyRankTwoHiddenKernel x).real S =
      (∫ y in S, oyRankTwoHiddenWeight x y)/oyRankTwoHiddenGroundState x := by
  rw [measureReal_def,oyRankTwoHiddenKernel,normalizedWeightedSectionKernel_apply _
    measurable_oyRankTwoHiddenENNWeight,withDensity_apply _ mS]
  have m : Measurable (fun y ↦ oyRankTwoHiddenENNWeight (x,y)) :=
    measurable_oyRankTwoHiddenENNWeight.comp measurable_prodMk_left
  have h (ν : Measure ℝ) (hi : Integrable (oyRankTwoHiddenWeight x) ν) :
      (∫⁻ y, oyRankTwoHiddenENNWeight (x,y) ∂ν).toReal = ∫ y, oyRankTwoHiddenWeight x y ∂ν := by
    have hPos (y : ℝ) : 0 ≤ oyRankTwoHiddenWeight x y := (exp_pos _).le
    change (∫⁻ y, ENNReal.ofReal (oyRankTwoHiddenWeight x y) ∂ν).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hPos),
      ENNReal.toReal_ofReal (integral_nonneg hPos)]
  rw [lintegral_const_mul _ m,ENNReal.toReal_mul,ENNReal.toReal_inv,weightedSectionMass,
    h volume (integrable_oyRankTwoHiddenWeight x),
    h (volume.restrict S) (integrable_oyRankTwoHiddenWeight x).integrableOn,oyRankTwoHiddenGroundState]
  rw [div_eq_mul_inv,mul_comm]

/-- The observed ranked half-gap through a positive time in the actual
two-line Brownian polymer. -/
@[expose] def oyRankTwoVisiblePast {t : ℝ} (ω : OYBrownianSample) (s : Ioc (0:ℝ) t) : ℝ :=
  (oyRankedLogPartition 1 1 (oyBrownianLines ω) 0 s.val -
    oyRankedLogPartition 1 1 (oyBrownianLines ω) 1 s.val)/2

/-- The driver's unobserved half-gap at the terminal time. -/
@[expose] def oyRankTwoHiddenCoordinate (t : ℝ) (ω : OYBrownianSample) : ℝ :=
  (oyBrownianLines ω 1 t-oyBrownianLines ω 0 t)/2

/-- The exact rank-two stochastic filtering input. It identifies the
hidden driver state conditional on the full observed gap history,
including its singular entrance from time zero. -/
@[expose] def ActualOYRankTwoHiddenFilterLaw : Prop :=
  ∀ (t : ℝ) (ht : 0 < t),
    let eval (p : Ioc (0:ℝ) t → ℝ) := p ⟨t,ht,le_rfl⟩
    oyBrownianLaw.map (fun ω ↦ (oyRankTwoVisiblePast ω,oyRankTwoHiddenCoordinate t ω)) =
      (oyBrownianLaw.map oyRankTwoVisiblePast).compProd
        (oyRankTwoHiddenKernel.comap eval (measurable_pi_apply _))

end HalfSpaceKPZ.Polymer
