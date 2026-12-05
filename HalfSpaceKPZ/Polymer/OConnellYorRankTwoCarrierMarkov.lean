module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoCarrierTransport
public import HalfSpaceKPZ.Probability.BrownianStationaryIncrements
import Mathlib.Probability.Independence.Kernel.IndepFun

/-! # Exact continuation of the narrow-wedge two-line carrier -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- The full stopped Brownian history is independent of the future
increment path. -/
theorem map_brownianPathLaw_stop_shift (T : ℝ≥0) :
    brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ (matsumotoYorStop T p,shiftedBrownianPath T p)) =
      (brownianPathLaw.map (matsumotoYorStop T)).prod brownianPathLaw := by
  let E (p : C(ℝ≥0,ℝ)) (s : ℝ≥0) := p s
  let S (p : Iic T → ℝ) (s : ℝ≥0) := p ⟨min s T,min_le_right _ _⟩
  have mS : Measurable S := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have h := (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.indepFun_shift T).comp
    measurable_id mS
  have h' : IndepFun ((E ∘ shiftedBrownianPath T)) (E ∘ matsumotoYorStop T) brownianPathLaw := h
  have hSigma : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0,ℝ)) =
      (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap E := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.pi,MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp,Function.comp_def,E]
  have hI : IndepFun (shiftedBrownianPath T) (matsumotoYorStop T) brownianPathLaw := by
    unfold IndepFun Kernel.IndepFun at h' ⊢
    rwa [←MeasurableSpace.comap_comp,←MeasurableSpace.comap_comp,←hSigma] at h'
  have hm := (indepFun_iff_map_prod_eq_prod_map_map (measurable_matsumotoYorStop T).aemeasurable
    (measurable_shiftedBrownianPath T).aemeasurable).mp hI.symm
  rwa [(hasLaw_shiftedBrownianPath T).map_eq] at hm

/-- At a positive time the narrow-wedge carrier continues from its
visible and hidden states using only fresh increments of the driver. -/
theorem oyRankTwoCarrierEntrance_add {T : ℝ≥0} (hT : 0 < T) (U : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    oyRankTwoCarrierEntrance (T+U) p =
      oyRankTwoCarrierStep U (oyRankTwoCarrierEntrance T p).1
        (oyRankTwoCarrierEntrance T p).2 (shiftedBrownianPath T p) := by
  let v (s : ℝ) := p s.toNNReal/√2
  let f (s : ℝ) := exp (2*v s)
  let A := ∫ u in (0:ℝ)..(T:ℝ),f u
  have cF : Continuous f :=
    continuous_exp.comp (((p.continuous.comp continuous_real_toNNReal).div_const _).const_mul _)
  have hA : 0 < A := intervalIntegral.integral_pos (show 0 < (T:ℝ) from hT) cF.continuousOn
    (fun _ _ ↦ (exp_pos _).le) ⟨0,left_mem_Icc.mpr T.coe_nonneg,exp_pos _⟩
  let w (s : ℝ) := v T+shiftedBrownianPath T p s.toNNReal/√2
  have hW (s : ℝ) (hs : 0 ≤ s) : w s = v ((T:ℝ)+s) := by
    unfold w v
    simp only [Real.toNNReal_coe,Real.toNNReal_add T.coe_nonneg hs]
    change p T/√2+(p (T+s.toNNReal)-p T)/√2 = p (T+s.toNNReal)/√2
    ring
  have hInt : (∫ u in (0:ℝ)..(U:ℝ), exp (2*w u)) = ∫ u in (T:ℝ)..((T+U:ℝ≥0):ℝ), f u := by
    calc
      _ = ∫ u in (0:ℝ)..(U:ℝ),f (u+(T:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le U.coe_nonneg] at hu
        have h := hW u hu.1
        change exp (2*w u) = exp (2*v (u+(T:ℝ)))
        rw [h,add_comm u]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right,zero_add,NNReal.coe_add,add_comm (U:ℝ)]
  have hStart : exp (log A-v T+v T) = A := by
    rw [sub_add_cancel,exp_log hA]
  change (log (∫ u in (0:ℝ)..((T+U:ℝ≥0):ℝ),f u)-v ((T+U:ℝ≥0):ℝ),v ((T+U:ℝ≥0):ℝ)) =
    (log (exp (log A-v T+v T)+(∫ u in (0:ℝ)..(U:ℝ), exp (2*w u)))-w U,w U)
  rw [hStart,hInt,hW U U.coe_nonneg,NNReal.coe_add]
  rw [intervalIntegral.integral_add_adjacent_intervals (cF.intervalIntegrable _ _)
    (cF.intervalIntegrable _ _)]

/-- A finite-start carrier also continues from its current two
coordinates using only the new Brownian increments. -/
theorem oyRankTwoCarrierStep_add (T U : ℝ≥0) (x v : ℝ) (p : C(ℝ≥0,ℝ)) :
    oyRankTwoCarrierStep (T+U) x v p =
      oyRankTwoCarrierStep U (oyRankTwoCarrierStep T x v p).1
        (oyRankTwoCarrierStep T x v p).2 (shiftedBrownianPath T p) := by
  let V (s : ℝ) := v+p s.toNNReal/√2
  let f (s : ℝ) := exp (2*V s)
  let A := exp (x+v)+(∫ s in (0:ℝ)..(T:ℝ), f s)
  have cF : Continuous f :=
    continuous_exp.comp ((((p.continuous.comp continuous_real_toNNReal).div_const _).const_add _).const_mul _)
  have hA : 0 < A := add_pos_of_pos_of_nonneg (exp_pos _)
    (intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ ↦ exp_nonneg _)
  let W (s : ℝ) := V T+shiftedBrownianPath T p s.toNNReal/√2
  have hW (s : ℝ) (hs : 0 ≤ s) : W s = V ((T:ℝ)+s) := by
    unfold W V
    simp only [Real.toNNReal_coe,Real.toNNReal_add T.coe_nonneg hs]
    change v+p T/√2+(p (T+s.toNNReal)-p T)/√2 = v+p (T+s.toNNReal)/√2
    ring
  have hInt : (∫ u in (0:ℝ)..(U:ℝ), exp (2*W u)) = ∫ u in (T:ℝ)..((T+U:ℝ≥0):ℝ), f u := by
    calc
      _ = ∫ u in (0:ℝ)..(U:ℝ),f (u+(T:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le U.coe_nonneg] at hu
        change exp (2*W u) = exp (2*V (u+(T:ℝ)))
        rw [hW u hu.1,add_comm u]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right,zero_add,NNReal.coe_add,add_comm (U:ℝ)]
  have hStart : exp (log A-V T+V T) = A := by rw [sub_add_cancel,exp_log hA]
  change (log (exp (x+v)+(∫ u in (0:ℝ)..((T+U:ℝ≥0):ℝ),f u))-V ((T+U:ℝ≥0):ℝ),V ((T+U:ℝ≥0):ℝ)) =
    (log (exp (log A-V T+V T)+(∫ u in (0:ℝ)..(U:ℝ), exp (2*W u)))-W U,W U)
  rw [hStart,hInt,hW U U.coe_nonneg]
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0:ℝ))
    (b := (T:ℝ)) (c := ((T+U:ℝ≥0):ℝ)) (cF.intervalIntegrable _ _) (cF.intervalIntegrable _ _)
  rw [←hAdd]
  simp only [A,add_assoc,NNReal.coe_add]

theorem oyRankTwoCarrierStep_stop {T U : ℝ≥0} (hU : U ≤ T) (x v : ℝ) (p : C(ℝ≥0,ℝ)) :
    oyRankTwoCarrierStep U x v (matsumotoYorStop T p) = oyRankTwoCarrierStep U x v p := by
  have hAt {t : ℝ≥0} (ht : t ≤ T) : matsumotoYorStop T p t = p t := by
    change p (min t T) = p t
    rw [min_eq_left ht]
  have hI : (∫ s in (0:ℝ)..(U:ℝ), exp (2*(v+matsumotoYorStop T p s.toNNReal/√2))) =
      ∫ s in (0:ℝ)..(U:ℝ), exp (2*(v+p s.toNNReal/√2)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le U.coe_nonneg] at hs
    change exp (2*(v+matsumotoYorStop T p s.toNNReal/√2)) = exp (2*(v+p s.toNNReal/√2))
    rw [hAt ((Real.toNNReal_mono hs.2).trans (by simpa only [Real.toNNReal_coe] using hU))]
  unfold oyRankTwoCarrierStep
  simp only [hI,Real.toNNReal_coe,hAt hU]

end HalfSpaceKPZ.Polymer
