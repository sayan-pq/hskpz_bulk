module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoSemigroup
public import HalfSpaceKPZ.Polymer.BrownianPitmanCenterGap
import Mathlib.Probability.Independence.InfinitePi

/-! # The actual two-line OY Brownian driving paths -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- The orthonormal centre and signed difference of the positive halves
of the actual two OY drivers. -/
@[expose] def oyRankTwoDriverPaths (ω : OYBrownianSample) : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) :=
  let p := ((ω 0).1,(ω 1).1)
  (normalizedBrownianCenter p,normalizedBrownianDifference p)

private theorem map_oyBrownianLaw_firstTwoPaths :
    oyBrownianLaw.map (fun ω ↦ ((ω 0).1,(ω 1).1)) = brownianPathLaw.prod brownianPathLaw := by
  let F (ω : OYBrownianSample) := (ω 0,ω 1)
  let G := Prod.map (Prod.fst : BrownianPathPair → C(ℝ≥0,ℝ)) (Prod.fst : BrownianPathPair → C(ℝ≥0,ℝ))
  have mF : Measurable F := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  change oyBrownianLaw.map (G ∘ F) = _
  rw [← Measure.map_map (measurable_fst.prodMap measurable_fst) mF,oyBrownianLaw,
    show (Measure.infinitePi (fun _ : ℕ ↦ brownianPathPairLaw)).map F = _ from
      Measure.infinitePi_map_eval_prod (by decide : (0:ℕ) ≠ 1)]
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst,brownianPathPairLaw,
    Measure.map_fst_prod,measure_univ,one_smul]

theorem map_oyBrownianLaw_rankTwoDriverPaths :
    oyBrownianLaw.map oyRankTwoDriverPaths = brownianPathLaw.prod brownianPathLaw := by
  have m : Measurable (fun ω : OYBrownianSample ↦ ((ω 0).1,(ω 1).1)) :=
    (measurable_fst.comp (measurable_pi_apply 0)).prodMk (measurable_fst.comp (measurable_pi_apply 1))
  change oyBrownianLaw.map ((fun p ↦ (normalizedBrownianCenter p,normalizedBrownianDifference p)) ∘
    (fun ω ↦ ((ω 0).1,(ω 1).1))) = _
  rw [← Measure.map_map (measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference) m,
    map_oyBrownianLaw_firstTwoPaths,map_normalizedBrownianCenter_difference]

private theorem ae_oyBrownianLaw_firstTwoPaths_zero :
    ∀ᵐ ω ∂oyBrownianLaw, (ω 0).1 0 = 0 ∧ (ω 1).1 0 = 0 := by
  let F (ω : OYBrownianSample) := ((ω 0).1,(ω 1).1)
  have mF : Measurable F := (measurable_fst.comp (measurable_pi_apply 0)).prodMk
    (measurable_fst.comp (measurable_pi_apply 1))
  have mS : MeasurableSet {p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) | p.1 0 = 0 ∧ p.2 0 = 0} :=
    (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) measurable_const)
  apply (ae_map_iff mF.aemeasurable mS).1
  rw [show oyBrownianLaw.map F = _ from map_oyBrownianLaw_firstTwoPaths]
  apply (Measure.ae_prod_iff_ae_ae mS).2
  filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp
  filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with q hq
  exact ⟨hp,hq⟩

/-- The true hidden and centre coordinates coincide with the independent
Brownian driver paths after dividing the latter by `√2`. -/
theorem ae_oyRankTwoDriverPaths_eq_coordinates :
    ∀ᵐ ω ∂oyBrownianLaw, ∀ t : ℝ≥0,
      (oyBrownianLines ω 0 t+oyBrownianLines ω 1 t)/2 = (oyRankTwoDriverPaths ω).1 t/√2 ∧
      oyRankTwoHiddenCoordinate t ω = (oyRankTwoDriverPaths ω).2 t/√2 := by
  filter_upwards [ae_oyBrownianLaw_firstTwoPaths_zero] with ω hω t
  have hh : (√(2:ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (√(2:ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h₀ : oyBrownianLines ω 0 t = (ω 0).1 t := by
    rw [oyBrownianLines,twoSidedBrownianPath_nonneg,hω.1,sub_zero]
  have h₁ : oyBrownianLines ω 1 t = (ω 1).1 t := by
    rw [oyBrownianLines,twoSidedBrownianPath_nonneg,hω.2,sub_zero]
  constructor
  · rw [h₀,h₁]
    simp only [oyRankTwoDriverPaths,normalizedBrownianCenter,smul_apply,smul_eq_mul,add_apply]
    field_simp
    rw [hh]
  · unfold oyRankTwoHiddenCoordinate
    rw [h₀,h₁]
    simp only [oyRankTwoDriverPaths,normalizedBrownianDifference,smul_apply,smul_eq_mul,sub_apply]
    field_simp
    rw [hh]

/-- With the independent centre removed, the actual two-line polymer
and its hidden coordinate are the narrow-wedge carrier. -/
theorem ae_oyRankTwoCarrierEntrance_eq_coordinates :
    ∀ᵐ ω ∂oyBrownianLaw, ∀ (T : ℝ≥0) (hT : 0 < T),
      (oyRankTwoVisiblePast (t := (T:ℝ)) ω ⟨T,show (0:ℝ) < T from hT,le_rfl⟩,
        oyRankTwoHiddenCoordinate T ω) = oyRankTwoCarrierEntrance T (oyRankTwoDriverPaths ω).2 := by
  filter_upwards [ae_oyRankTwoDriverPaths_eq_coordinates] with ω hω T hT
  let f := oyBrownianLines ω
  let p := (oyRankTwoDriverPaths ω).2
  have f₀ : f 0 0 = 0 := twoSidedBrownianPath_zero _
  have f₁ : f 1 0 = 0 := twoSidedBrownianPath_zero _
  have hInt : oyPitmanGapIntegral 1 f 0 0 T = ∫ u in 0..(T:ℝ), exp (2*(p u.toNNReal/√2)) := by
    unfold oyPitmanGapIntegral
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le T.coe_nonneg] at hu
    have h := (hω u.toNNReal).2
    rw [Real.coe_toNNReal u hu.1] at h
    change (f 1 u-f 0 u)/2 = p u.toNNReal/√2 at h
    simp only [one_mul,zero_add]
    congr 1
    linarith
  have hGap := (oyRankedLogPartition_rankTwo_centre_gap f f₀ f₁ (show (0:ℝ) < T from hT)).2
  have hV := (hω T).2
  change (f 1 T-f 0 T)/2 = p T/√2 at hV
  apply Prod.ext
  · change (oyRankedLogPartition 1 1 f 0 T-oyRankedLogPartition 1 1 f 1 T)/2 =
      log (∫ u in 0..(T:ℝ), exp (2*(p u.toNNReal/√2)))-p ((T:ℝ).toNNReal)/√2
    rw [hGap,hInt,hV,Real.toNNReal_coe]
    ring
  · change (f 1 T-f 0 T)/2 = p ((T:ℝ).toNNReal)/√2
    rwa [Real.toNNReal_coe]

end HalfSpaceKPZ.Polymer
