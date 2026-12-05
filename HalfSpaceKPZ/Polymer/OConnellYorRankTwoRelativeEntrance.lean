module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoRelativeKernel
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoVisibleMarkov

/-! # The positive-time entrance law of the relative rank-two process -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The observed half-gap of the actual rank-two process at time (T). -/
@[expose] def oyRankTwoRelativeState (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : ℝ :=
  (oyRankTwoCarrierEntrance T p).1

theorem measurable_oyRankTwoRelativeState (T : ℝ≥0) :
    Measurable (oyRankTwoRelativeState T) := by
  have mA := (measurable_matsumotoYorPrimitive T).comp measurable_matsumotoYorHalfPath
  have mB := (ContinuousMap.measurable_eval T).comp measurable_matsumotoYorHalfPath
  have h : oyRankTwoRelativeState T = fun p ↦
      Real.log (matsumotoYorPrimitive (matsumotoYorHalfPath p) T)-matsumotoYorHalfPath p T := by
    funext p
    unfold oyRankTwoRelativeState oyRankTwoCarrierEntrance matsumotoYorPrimitive
    simp only [matsumotoYorHalfPath,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm,Real.toNNReal_coe]
  rw [h]
  exact mA.log.sub mB

theorem oyRankTwoCarrierHistory_apply {T : ℝ≥0} (p : C(ℝ≥0,ℝ))
    (s : Ioc (0:ℝ) (T:ℝ)) :
    oyRankTwoCarrierHistory (T:ℝ) p s = oyRankTwoRelativeState s.val.toNNReal p := by
  let S := s.val.toNNReal
  have hs : (S:ℝ) = s.val := Real.coe_toNNReal _ s.property.1.le
  have hS : 0 < S := by
    rw [←NNReal.coe_pos,hs]
    exact s.property.1
  have h := congrArg Prod.fst (oyRankTwoCarrierHistory_time S hS p)
  change _ = oyRankTwoRelativeState S p at h
  rw [←h]
  simp only [oyRankTwoCarrierHistory,matsumotoYorVisiblePast,hs]

theorem map_oyRankTwoCarrierHistory_next_toda {T U : ℝ≥0} (hT : 0 < T) (hU : 0 < U) :
    let V := oyRankTwoCarrierHistory (T:ℝ)
    let e (x : Ioc (0:ℝ) (T:ℝ) → ℝ) := x ⟨T,show (0:ℝ) < T from hT,le_rfl⟩
    brownianPathLaw.map (fun p ↦ (V p,oyRankTwoRelativeState (T+U) p)) =
      (brownianPathLaw.map V).compProd
        ((oyRankTwoRelativeTodaKernel U).comap e (measurable_pi_apply _)) := by
  let _ := isMarkovKernel_oyRankTwoRelativeTodaKernel hU
  exact map_oyRankTwoCarrierHistory_next hT _ (map_oyRankTwoCarrierStep_visible hU)

theorem map_oyRankTwoRelativeState_next {T U : ℝ≥0} (hT : 0 < T) (hU : 0 < U) :
    brownianPathLaw.map (fun p ↦ (oyRankTwoRelativeState T p,oyRankTwoRelativeState (T+U) p)) =
      (brownianPathLaw.map (oyRankTwoRelativeState T)).compProd (oyRankTwoRelativeTodaKernel U) := by
  let V := oyRankTwoCarrierHistory (T:ℝ)
  let e (x : Ioc (0:ℝ) (T:ℝ) → ℝ) := x ⟨T,show (0:ℝ) < T from hT,le_rfl⟩
  let K := oyRankTwoRelativeTodaKernel U
  have mV : Measurable V :=
    (measurable_matsumotoYorVisiblePast (T:ℝ)).comp measurable_matsumotoYorHalfPath
  have me : Measurable e := measurable_pi_apply _
  have he : e ∘ V = oyRankTwoRelativeState T :=
    funext fun p ↦ congrArg Prod.fst (oyRankTwoCarrierHistory_time T hT p)
  let _ := isMarkovKernel_oyRankTwoRelativeTodaKernel hU
  have h := congrArg (Measure.map (Prod.map e (id : ℝ → ℝ)))
    (map_oyRankTwoCarrierHistory_next_toda hT hU)
  change (brownianPathLaw.map (fun p ↦ (V p,oyRankTwoRelativeState (T+U) p))).map
      (Prod.map e id) = ((brownianPathLaw.map V).compProd (K.comap e me)).map (Prod.map e id) at h
  rw [map_compProd_comap_history _ _ _ me,Measure.map_map me mV,he,
    Measure.map_map (me.prodMap measurable_id) (mV.prodMk (measurable_oyRankTwoRelativeState _))] at h
  simpa only [Function.comp_def,Prod.map_apply,id_eq,show ∀ p, e (V p) = _ from congrFun he] using h

@[expose] def oyRankTwoRelativeEntranceWeight (T : ℝ≥0) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (oyRankTwoRelativeHTransition (T/2) x y)
    ∂(brownianPathLaw.map (oyRankTwoRelativeState (T/2)))

private theorem measurable_oyRankTwoRelativeEntranceWeight {T : ℝ≥0} (hT : 0 < T) :
    Measurable (oyRankTwoRelativeEntranceWeight T) := by
  unfold oyRankTwoRelativeEntranceWeight
  have h : 0 < T/2 := div_pos hT (by norm_num)
  exact ((measurable_oyRankTwoRelativeHTransition h).ennreal_ofReal.comp measurable_swap).lintegral_prod_right'

private theorem map_oyRankTwoRelativeState_eq_entranceWeight {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw.map (oyRankTwoRelativeState T) =
      volume.withDensity (oyRankTwoRelativeEntranceWeight T) := by
  let S := T/2
  have hS : 0 < S := div_pos hT (by norm_num)
  have hST : S+S = T := by
    apply NNReal.eq
    change (T:ℝ)/2+(T:ℝ)/2 = T
    ring
  let ν := brownianPathLaw.map (oyRankTwoRelativeState S)
  let K := oyRankTwoRelativeTodaKernel S
  let _ := isMarkovKernel_oyRankTwoRelativeTodaKernel hS
  have h := congrArg (Measure.map Prod.snd) (map_oyRankTwoRelativeState_next hS hS)
  rw [Measure.map_map measurable_snd ((measurable_oyRankTwoRelativeState S).prodMk
    (measurable_oyRankTwoRelativeState (S+S)))] at h
  change brownianPathLaw.map (oyRankTwoRelativeState (S+S)) = (ν.compProd K).map Prod.snd at h
  rw [hST] at h
  rw [h]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_snd hs,Measure.compProd_apply (measurable_snd hs),
    withDensity_apply _ hs]
  have hSec (x : ℝ) : Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s := rfl
  simp_rw [hSec,show ∀ x, K x = _ from oyRankTwoRelativeTodaKernel_apply hS,
    withDensity_apply _ hs,←lintegral_indicator hs]
  let G (z : ℝ × ℝ) := ENNReal.ofReal (oyRankTwoRelativeHTransition S z.1 z.2)
  have mG : Measurable G := (measurable_oyRankTwoRelativeHTransition hS).ennreal_ofReal
  let F := (Prod.snd ⁻¹' s).indicator G
  have mF : Measurable F := mG.indicator (measurable_snd hs)
  have aF : AEMeasurable (Function.uncurry (fun x y : ℝ ↦ F (x,y))) (ν.prod (volume : Measure ℝ)) :=
    mF.aemeasurable
  change (∫⁻ x, ∫⁻ y, F (x,y) ∂volume ∂ν) = _
  rw [lintegral_lintegral_swap aF]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy]
    apply lintegral_congr
    intro x
    exact indicator_of_mem (show (x,y) ∈ Prod.snd ⁻¹' s from hy) G
  · rw [indicator_of_notMem hy]
    have hf (x : ℝ) : F (x,y) = 0 := indicator_of_notMem (show (x,y) ∉ Prod.snd ⁻¹' s from hy) G
    simp only [hf,lintegral_zero]

/-- A nonnegative real-valued version of the density at every positive time. -/
@[expose] def oyRankTwoRelativeEntranceDensity (T : ℝ≥0) (y : ℝ) : ℝ :=
  (oyRankTwoRelativeEntranceWeight T y).toReal

theorem measurable_oyRankTwoRelativeEntranceDensity {T : ℝ≥0} (hT : 0 < T) :
    Measurable (oyRankTwoRelativeEntranceDensity T) :=
  (measurable_oyRankTwoRelativeEntranceWeight hT).ennreal_toReal

theorem oyRankTwoRelativeEntranceDensity_nonneg (T : ℝ≥0) (y : ℝ) :
    0 ≤ oyRankTwoRelativeEntranceDensity T y := ENNReal.toReal_nonneg

theorem map_oyRankTwoRelativeState_eq_entranceDensity {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw.map (oyRankTwoRelativeState T) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (oyRankTwoRelativeEntranceDensity T y)) := by
  have h := map_oyRankTwoRelativeState_eq_entranceWeight hT
  rw [h]
  have hMass : (∫⁻ y, oyRankTwoRelativeEntranceWeight T y) ≠ ∞ := by
    have h' := withDensity_apply (μ := (volume : Measure ℝ)) (oyRankTwoRelativeEntranceWeight T)
      MeasurableSet.univ
    rw [Measure.restrict_univ] at h'
    rw [←h',←h,Measure.map_apply
      (measurable_oyRankTwoRelativeState T) MeasurableSet.univ,preimage_univ,measure_univ]
    exact ENNReal.one_ne_top
  apply withDensity_congr_ae
  exact (ofReal_toReal_ae_eq (ae_lt_top' (measurable_oyRankTwoRelativeEntranceWeight hT).aemeasurable hMass)).symm

end HalfSpaceKPZ.Polymer
