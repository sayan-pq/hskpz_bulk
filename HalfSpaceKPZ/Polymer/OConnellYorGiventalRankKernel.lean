module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankGenerator
public import HalfSpaceKPZ.Polymer.WhittakerBaxterEigenfunction
public import HalfSpaceKPZ.Probability.WeightedProductSections
import HalfSpaceKPZ.Polymer.WhittakerPlancherelRankOne
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The normalized Whittaker branching kernel for a Toda row -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The zero-spectral Whittaker ground-state mass of the full lower
Givental triangle, in the orientation of the OY ranked paths. -/
@[expose] def oyTodaWhittakerGroundState {n : ℕ} (x : Fin (n+1) → ℝ) : ℝ :=
  (grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -x i)).re

private theorem ofReal_oyTodaWhittakerGroundState {n : ℕ} (x : Fin (n+1) → ℝ) :
    (oyTodaWhittakerGroundState x : ℂ) = grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -x i) := by
  have h := ofReal_norm_grskComplexWhittakerIntegral_real (fun _ ↦ 0) (fun i ↦ -x i)
  simp only [Complex.ofReal_zero] at h
  unfold oyTodaWhittakerGroundState
  rw [← h,Complex.ofReal_re]

@[simp] theorem oyTodaWhittakerGroundState_rankOne (x : Fin 1 → ℝ) :
    oyTodaWhittakerGroundState x = 1 := by
  simp [oyTodaWhittakerGroundState,grskComplexWhittakerIntegral_rankOne]

private theorem integrable_oyGivental_groundState_rankStep {n : ℕ} (x : Fin (n+2) → ℝ) :
    Integrable (fun y : Fin (n+1) → ℝ ↦ oyGiventalRankLink x y*oyTodaWhittakerGroundState y) := by
  have h := integrable_whittakerGiventalLink_grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) x
  have hRe := (Complex.reCLM.integrable_comp h)
  have hEq (y : Fin (n+1) → ℝ) :
      (whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates y)*
        grskComplexWhittakerIntegral (fun _ ↦ 0) (fun i ↦ -y i)).re =
        oyGiventalRankLink x y*oyTodaWhittakerGroundState y := by
    rw [← ofReal_oyTodaWhittakerGroundState y]
    change (whittakerGiventalLink 0 (fun i ↦ exp (x i)) (fun i ↦ exp (y i))*_).re = _
    rw [← ofReal_oyGiventalRankLink_eq_whittaker,← Complex.ofReal_mul,Complex.ofReal_re]
  exact hRe.congr (ae_of_all _ hEq)

/-- The row link normalizes exactly by the zero-spectral Whittaker
recursion. The inner factor integrates the remaining lower triangle. -/
theorem oyTodaWhittakerGroundState_rankStep {n : ℕ} (x : Fin (n+2) → ℝ) :
    (∫ y : Fin (n+1) → ℝ, oyGiventalRankLink x y*oyTodaWhittakerGroundState y) =
      oyTodaWhittakerGroundState x := by
  let C (y : Fin (n+1) → ℝ) := whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates y)*
    grskComplexWhittakerIntegral (fun _ ↦ 0) (fun i ↦ -y i)
  have h : Integrable C := integrable_whittakerGiventalLink_grskComplexWhittakerIntegral (fun _ ↦ 0) x
  have hRe (y : Fin (n+1) → ℝ) : C y = ((oyGiventalRankLink x y*oyTodaWhittakerGroundState y : ℝ) : ℂ) := by
    unfold C
    rw [Complex.ofReal_mul,ofReal_oyTodaWhittakerGroundState y]
    rw [ofReal_oyGiventalRankLink_eq_whittaker]
    rfl
  have hMass : grskComplexWhittakerIntegral (fun _ ↦ 0) (fun i ↦ -x i) = ∫ y, C y := by
    rw [grskComplexWhittakerIntegral_rank_step_of_finite]
    simp only [neg_neg]
    let f (e : Fin (n+1) → ℝ) := whittakerGiventalLink 0 (whittakerLogCoordinates x)
      (whittakerLogCoordinates (fun i ↦ -e i))*grskComplexWhittakerIntegral (fun _ ↦ 0) e
    change (∫ e, f e) = _
    rw [← (Measure.measurePreserving_neg (volume : Measure (Fin (n+1) → ℝ))).integral_comp
      (MeasurableEquiv.neg _).measurableEmbedding f]
    apply integral_congr_ae
    refine ae_of_all _ fun y ↦ ?_
    change f (-y) = C y
    simp only [f,C,show -y = fun i ↦ -y i from rfl,neg_neg]
  change _ = (grskComplexWhittakerIntegral (fun _ ↦ 0) (fun i ↦ -x i)).re
  rw [hMass]
  change _ = RCLike.re (∫ y, C y)
  rw [← integral_re h]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  change oyGiventalRankLink x y*oyTodaWhittakerGroundState y = (C y).re
  rw [hRe,Complex.ofReal_re]

theorem oyTodaWhittakerGroundState_pos {n : ℕ} (x : Fin (n+1) → ℝ) :
    0 < oyTodaWhittakerGroundState x := by
  induction n with
  | zero => rw [oyTodaWhittakerGroundState_rankOne]; exact zero_lt_one
  | succ n ih =>
    rw [← oyTodaWhittakerGroundState_rankStep]
    have hPos (y : Fin (n+1) → ℝ) : 0 < oyGiventalRankLink x y*oyTodaWhittakerGroundState y :=
      mul_pos (exp_pos _) (ih y)
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ (hPos y).le)
      (integrable_oyGivental_groundState_rankStep x)]
    have hSupport : Function.support (fun y ↦ oyGiventalRankLink x y*oyTodaWhittakerGroundState y) = univ := by
      ext y
      exact ⟨fun _ ↦ mem_univ _,fun _ ↦ (hPos y).ne'⟩
    rw [hSupport]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)

theorem measurable_oyTodaWhittakerGroundState {n : ℕ} :
    Measurable (oyTodaWhittakerGroundState (n := n)) :=
  Complex.measurable_re.comp ((measurable_grskComplexWhittakerIntegral _).comp (by fun_prop))

/-- The adjacent-rank hidden density, before normalizing its lower row. -/
@[expose] def oyGiventalRankHiddenWeight {n : ℕ} (p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (oyGiventalRankLink p.1 p.2*oyTodaWhittakerGroundState p.2)

private theorem measurable_oyGiventalRankHiddenWeight {n : ℕ} :
    Measurable (oyGiventalRankHiddenWeight (n := n)) := by
  have hLink : Continuous (fun p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) ↦
      oyGiventalRankLink p.1 p.2) := by
    unfold oyGiventalRankLink whittakerGiventalLogEnergy
    fun_prop
  exact (hLink.measurable.mul (measurable_oyTodaWhittakerGroundState.comp measurable_snd)).ennreal_ofReal

/-- Given the current upper row, the normalized branching kernel
produces the next row, with the rest of the triangle integrated out. -/
@[expose] def oyGiventalRankHiddenKernel (n : ℕ) : Kernel (Fin (n+2) → ℝ) (Fin (n+1) → ℝ) :=
  normalizedWeightedSectionKernel volume oyGiventalRankHiddenWeight

private theorem weightedSectionMass_oyGiventalRankHiddenWeight {n : ℕ} (x : Fin (n+2) → ℝ) :
    weightedSectionMass volume oyGiventalRankHiddenWeight x = ENNReal.ofReal (oyTodaWhittakerGroundState x) := by
  unfold weightedSectionMass
  change (∫⁻ y : Fin (n+1) → ℝ, ENNReal.ofReal (oyGiventalRankLink x y*oyTodaWhittakerGroundState y)) = _
  have hNonneg : ∀ y : Fin (n+1) → ℝ, 0 ≤ oyGiventalRankLink x y*oyTodaWhittakerGroundState y :=
    fun y ↦ (mul_pos (exp_pos _) (oyTodaWhittakerGroundState_pos y)).le
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_oyGivental_groundState_rankStep x)
    (ae_of_all _ hNonneg),oyTodaWhittakerGroundState_rankStep]

theorem oyGiventalRankHiddenKernel_apply {n : ℕ} (x : Fin (n+2) → ℝ) :
    oyGiventalRankHiddenKernel n x = volume.withDensity (fun y ↦ ENNReal.ofReal
      (oyGiventalRankLink x y*oyTodaWhittakerGroundState y/oyTodaWhittakerGroundState x)) := by
  rw [oyGiventalRankHiddenKernel,normalizedWeightedSectionKernel_apply _ measurable_oyGiventalRankHiddenWeight,
    weightedSectionMass_oyGiventalRankHiddenWeight]
  congr 1
  funext y
  change (ENNReal.ofReal (oyTodaWhittakerGroundState x))⁻¹*
    ENNReal.ofReal (oyGiventalRankLink x y*oyTodaWhittakerGroundState y) = _
  rw [ENNReal.ofReal_div_of_pos (oyTodaWhittakerGroundState_pos x),div_eq_mul_inv,mul_comm]

theorem isMarkovKernel_oyGiventalRankHiddenKernel (n : ℕ) : IsMarkovKernel (oyGiventalRankHiddenKernel n) := by
  constructor
  intro x
  constructor
  rw [oyGiventalRankHiddenKernel,normalizedWeightedSectionKernel_apply _ measurable_oyGiventalRankHiddenWeight,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have m : Measurable (fun y ↦ oyGiventalRankHiddenWeight (x,y)) :=
    measurable_oyGiventalRankHiddenWeight.comp measurable_prodMk_left
  rw [lintegral_const_mul _ m]
  change (weightedSectionMass volume oyGiventalRankHiddenWeight x)⁻¹ *
    (weightedSectionMass volume oyGiventalRankHiddenWeight x) = 1
  rw [weightedSectionMass_oyGiventalRankHiddenWeight]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (oyTodaWhittakerGroundState_pos x)).ne'
    ENNReal.ofReal_ne_top

end HalfSpaceKPZ.Polymer
