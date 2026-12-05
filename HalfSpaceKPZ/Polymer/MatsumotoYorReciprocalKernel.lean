module

public import HalfSpaceKPZ.Polymer.MatsumotoYorActualOY
public import HalfSpaceKPZ.Probability.ReciprocalShiftDisintegration
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The two-line hidden density in reciprocal coordinates -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The hidden density in the reciprocal coordinate, before normalization. -/
@[expose] def matsumotoYorReciprocalWeight (p : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < p.2 then ENNReal.ofReal (exp (-p.2-exp (-2*p.1)/p.2)/p.2) else 0

theorem measurable_matsumotoYorReciprocalWeight : Measurable matsumotoYorReciprocalWeight := by
  unfold matsumotoYorReciprocalWeight
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

/-- Normalize by the same mass as the original half-gap kernel. -/
@[expose] def matsumotoYorReciprocalDensity (p : ℝ × ℝ) : ℝ≥0∞ :=
  (weightedSectionMass volume oyRankTwoHiddenENNWeight p.1)⁻¹ * matsumotoYorReciprocalWeight p

private theorem measurable_oyRankTwoHiddenENNWeight_local :
    Measurable oyRankTwoHiddenENNWeight := by
  unfold oyRankTwoHiddenENNWeight oyRankTwoHiddenWeight oyRankTwoHiddenRight oyRankTwoHiddenLeft
  fun_prop

theorem measurable_matsumotoYorReciprocalDensity : Measurable matsumotoYorReciprocalDensity :=
  ((measurable_weightedSectionMass volume measurable_oyRankTwoHiddenENNWeight_local).inv.comp measurable_fst).mul
    measurable_matsumotoYorReciprocalWeight

/-- Change from the terminal driving half-gap to the reciprocal primitive. -/
@[expose] def matsumotoYorHiddenToReciprocal (x v : ℝ) : ℝ := exp (-x-v)

/-- The inverse coordinate on positive reciprocals. -/
@[expose] def matsumotoYorReciprocalToHidden (x r : ℝ) : ℝ := -x-log r

theorem matsumotoYorReciprocalToHidden_leftInverse (x : ℝ) :
    Function.LeftInverse (matsumotoYorReciprocalToHidden x) (matsumotoYorHiddenToReciprocal x) := by
  intro v
  unfold matsumotoYorReciprocalToHidden matsumotoYorHiddenToReciprocal
  rw [log_exp]
  ring

private theorem matsumotoYorHiddenToReciprocal_image (x : ℝ) :
    matsumotoYorHiddenToReciprocal x '' (univ : Set ℝ) = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨v,_,rfl⟩
    exact exp_pos _
  · intro hr
    refine ⟨matsumotoYorReciprocalToHidden x r,mem_univ _,?_⟩
    unfold matsumotoYorHiddenToReciprocal matsumotoYorReciprocalToHidden
    rw [show -x-(-x-log r) = log r by ring,exp_log hr]

private theorem matsumotoYorReciprocalWeight_deriv (x v : ℝ) :
    ENNReal.ofReal (matsumotoYorHiddenToReciprocal x v) *
      matsumotoYorReciprocalWeight (x,matsumotoYorHiddenToReciprocal x v) =
      oyRankTwoHiddenENNWeight (x,v) := by
  let r := matsumotoYorHiddenToReciprocal x v
  have hr : 0 < r := exp_pos _
  have hE : exp (-2*x)/r = exp (v-x) := by
    unfold r matsumotoYorHiddenToReciprocal
    rw [← exp_sub]
    congr 1
    ring
  change ENNReal.ofReal r * (if 0 < r then ENNReal.ofReal (exp (-r-exp (-2*x)/r)/r) else 0) = _
  rw [ite_eq_left hr,← ENNReal.ofReal_mul hr.le,hE]
  unfold oyRankTwoHiddenENNWeight oyRankTwoHiddenWeight oyRankTwoHiddenLeft oyRankTwoHiddenRight
  congr 1
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hr.ne']
  change exp (-exp (-x-v)-exp (v-x)) = _
  congr 1
  rw [show -x-v = -v-x by ring]
  ring

private theorem lintegral_matsumotoYorReciprocalWeight (x : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r, matsumotoYorReciprocalWeight (x,r)*g r) =
      ∫⁻ v, oyRankTwoHiddenENNWeight (x,v)*g (matsumotoYorHiddenToReciprocal x v) := by
  let F := matsumotoYorHiddenToReciprocal x
  have hD (v : ℝ) : HasDerivWithinAt F (-F v) univ v := by
    have h : HasDerivAt (fun y : ℝ ↦ -x-y) (-1) v := by
      simpa only [id_eq] using (hasDerivAt_id v).const_sub (-x)
    change HasDerivWithinAt (fun u : ℝ ↦ exp (-x-u)) (-exp (-x-v)) univ v
    simpa only [mul_neg,mul_one] using h.exp.hasDerivWithinAt (s := univ)
  have hI := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun v _ ↦ hD v) (matsumotoYorReciprocalToHidden_leftInverse x).injective.injOn
    (fun r ↦ matsumotoYorReciprocalWeight (x,r)*g r)
  rw [show F '' univ = Ioi 0 from matsumotoYorHiddenToReciprocal_image x,Measure.restrict_univ] at hI
  have hR : (Ioi (0:ℝ)).indicator (fun r ↦ matsumotoYorReciprocalWeight (x,r)*g r) =
      fun r ↦ matsumotoYorReciprocalWeight (x,r)*g r := by
    funext r
    by_cases h : 0 < r
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      simp only [matsumotoYorReciprocalWeight,ite_eq_right h,zero_mul]
  rw [← hR,lintegral_indicator measurableSet_Ioi,hI]
  apply lintegral_congr
  intro v
  rw [abs_neg,abs_of_pos (show 0 < F v from exp_pos _),← mul_assoc]
  rw [matsumotoYorReciprocalWeight_deriv]

/-- The reciprocal kernel is exactly the pushforward of the existing
normalized Givental half-gap kernel. -/
theorem map_oyRankTwoHiddenKernel_eq_reciprocal (x : ℝ) :
    (oyRankTwoHiddenKernel x).map (matsumotoYorHiddenToReciprocal x) =
      volume.withDensity (fun r ↦ matsumotoYorReciprocalDensity (x,r)) := by
  let C := (weightedSectionMass volume oyRankTwoHiddenENNWeight x)⁻¹
  have mF : Measurable (matsumotoYorHiddenToReciprocal x) := by
    unfold matsumotoYorHiddenToReciprocal
    fun_prop
  ext I hI
  rw [Measure.map_apply mF hI,oyRankTwoHiddenKernel,
    normalizedWeightedSectionKernel_apply _ measurable_oyRankTwoHiddenENNWeight_local,
    withDensity_apply _ (mF hI),withDensity_apply _ hI]
  have mW : Measurable (fun r ↦ matsumotoYorReciprocalWeight (x,r)) :=
    measurable_matsumotoYorReciprocalWeight.comp measurable_prodMk_left
  have mK : Measurable (fun v ↦ oyRankTwoHiddenENNWeight (x,v)) :=
    measurable_oyRankTwoHiddenENNWeight_local.comp measurable_prodMk_left
  change (∫⁻ v in matsumotoYorHiddenToReciprocal x ⁻¹' I, C*oyRankTwoHiddenENNWeight (x,v)) =
    ∫⁻ v in I, C*matsumotoYorReciprocalWeight (x,v)
  rw [lintegral_const_mul _ mK,lintegral_const_mul _ mW]
  congr 1
  have h := lintegral_matsumotoYorReciprocalWeight x (I.indicator 1)
  have hI' : (matsumotoYorHiddenToReciprocal x ⁻¹' I).indicator
      (fun v ↦ oyRankTwoHiddenENNWeight (x,v)) =
      fun v ↦ oyRankTwoHiddenENNWeight (x,v)*I.indicator 1 (matsumotoYorHiddenToReciprocal x v) := by
    funext v
    by_cases hv : matsumotoYorHiddenToReciprocal x v ∈ I
    · simp [hv]
    · simp [hv]
  have hI'' : I.indicator (fun v ↦ matsumotoYorReciprocalWeight (x,v)) =
      fun v ↦ matsumotoYorReciprocalWeight (x,v)*I.indicator 1 v := by
    funext v
    by_cases hv : v ∈ I <;> simp [hv]
  rw [← hI'',← hI',lintegral_indicator hI,lintegral_indicator (mF hI)] at h
  exact h.symm

theorem lintegral_matsumotoYorReciprocalDensity_eq_one (x : ℝ) :
    (∫⁻ r, matsumotoYorReciprocalDensity (x,r)) = 1 := by
  let : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  have mF : Measurable (matsumotoYorHiddenToReciprocal x) := by
    unfold matsumotoYorHiddenToReciprocal
    fun_prop
  have h := congrArg (fun μ : Measure ℝ ↦ μ univ) (map_oyRankTwoHiddenKernel_eq_reciprocal x)
  rwa [Measure.map_apply mF MeasurableSet.univ,preimage_univ,measure_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,eq_comm] at h

end HalfSpaceKPZ.Polymer
