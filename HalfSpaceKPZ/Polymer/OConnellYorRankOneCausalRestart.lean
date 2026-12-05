module

public import HalfSpaceKPZ.Polymer.OConnellYorRankOneFiniteKernel
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalLowerPathReadout
import HalfSpaceKPZ.Polymer.OConnellYorRankOneTodaLaw

/-! # Actual Markov restart of the one-line lower path -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

private def oyRankOneAnchoredPath (p : C(ℝ≥0,ℝ)) : Fin 1 → C(Ioi (0:ℝ),ℝ) :=
  fun _ ↦ ⟨fun s ↦ p s.val.toNNReal-p 0,
    (p.continuous.comp (continuous_real_toNNReal.comp continuous_subtypeVal)).sub continuous_const⟩

private theorem measurable_oyRankOneAnchoredPath : Measurable oyRankOneAnchoredPath :=
  Measurable.of_eval fun _ ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (ContinuousMap.measurable_eval t.val.toNNReal).sub (ContinuousMap.measurable_eval 0)

private theorem oyRankedPathLaw_rankOne_eq_anchor :
    oyRankedPathLaw 0 1 = brownianPathLaw.map oyRankOneAnchoredPath := by
  let F (p : OYBrownianSample) := (p 0).1
  have mF : Measurable F := measurable_fst.comp (measurable_pi_apply 0)
  have h : oyRankedPath 0 1 ∘ oyBrownianLines = oyRankOneAnchoredPath ∘ F := by
    funext p i
    ext t
    have hi : i = 0 := Fin.eq_zero _
    subst i
    change oyRankedLogPartition 0 1 (oyBrownianLines p) 0 t.val =
      (p 0).1 t.val.toNNReal-(p 0).1 0
    rw [oyRankedLogPartition_top 0 1 _ t.property.le,oyPartition_zero,Real.log_exp,one_mul]
    change twoSidedBrownianPath (p 0) t.val-twoSidedBrownianPath (p 0) 0 = _
    have h' := twoSidedBrownianPath_nonneg (p 0) t.val.toNNReal
    rw [Real.coe_toNNReal _ t.property.le] at h'
    rw [h',twoSidedBrownianPath_zero,sub_zero]
  rw [oyRankedPathLaw,h,←Measure.map_map measurable_oyRankOneAnchoredPath mF,
    show oyBrownianLaw.map F = _ from map_oyBrownianLaw_firstPath]

theorem actualOYLowerPathRestart_rankOne : ActualOYLowerPathRestart 0 oyRankOneFiniteKernel := by
  intro a ha
  let T := a.toNNReal
  let Ω := C(ℝ≥0,ℝ)
  let D := Fin 1 → C(Ioi (0:ℝ),ℝ)
  let Q := oyRankOneAnchoredPath
  let A := oyGiventalLowerPast (n := 0) ha
  let F := oyGiventalLowerFuture (n := 0) ha
  let e (p : D) (i : Fin 1) := p i ⟨a,ha⟩
  let G (p : D × Ω) := oyRankOneFiniteDriver (e p.1 0) p.2
  let P := brownianPathLaw
  have mQ : Measurable Q := measurable_oyRankOneAnchoredPath
  have mA : Measurable A := measurable_oyGiventalLowerPast 0 ha
  have mF : Measurable F := measurable_oyGiventalLowerFuture 0 ha
  have me : Measurable e := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have mE : Measurable (fun p : D × Ω ↦ (e p.1 0,p.2)) :=
    ((measurable_pi_apply 0).comp (me.comp measurable_fst)).prodMk measurable_snd
  have mG : Measurable G := measurable_oyRankOneFiniteDriver.comp mE
  let S := A ∘ Q
  have mS : Measurable S := mA.comp mQ
  let H (p : D × Ω) := (p.1,G p)
  have mH : Measurable H := measurable_fst.prodMk mG
  let K := oyRankOneFiniteKernel.comap e me
  let _ : IsMarkovKernel oyRankOneFiniteKernel := isMarkovKernel_oyRankOneFiniteKernel
  let _ : IsMarkovKernel K := inferInstance
  have hT : (T:ℝ) = a := Real.coe_toNNReal _ ha.le
  have hMin (s : Ioi (0:ℝ)) : (min a s.val).toNNReal = min s.val.toNNReal T := by
    apply NNReal.eq
    rw [NNReal.coe_min,Real.coe_toNNReal _ (le_min ha.le s.property.le),hT,
      Real.coe_toNNReal _ s.property.le,min_comm]
  have hStop (p : Ω) : S (matsumotoYorStop T p) = S p := by
    funext i
    ext s
    change p (min (min a s.val).toNNReal T)-p (min 0 T) = p (min a s.val).toNNReal-p 0
    rw [hMin,min_assoc,min_self,min_eq_left (show 0 ≤ T from zero_le)]
  have hRead (p : Ω) : (S p,F (Q p)) = H (S p,shiftedBrownianPath T p) := by
    apply Prod.ext
    · rfl
    · funext i
      ext t
      have hTime : (a+max 0 t).toNNReal = T+t.toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_add,hT,Real.coe_toNNReal _ (add_nonneg ha.le (le_max_left _ _)),
          Real.coe_toNNReal']
        simp [max_comm]
      change p (a+max 0 t).toNNReal-p 0 =
        p (min a a).toNNReal-p 0+(p (T+t.toNNReal)-p T)
      rw [hTime,min_self]
      change p (T+t.toNNReal)-p 0 = p T-p 0+(p (T+t.toNNReal)-p T)
      ring
  have hPair : P.map (fun p ↦ (S p,shiftedBrownianPath T p)) = (P.map S).prod P := by
    have h := congrArg (Measure.map (Prod.map S (id : Ω → Ω))) (map_brownianPathLaw_stop_shift T)
    rw [Measure.map_map (mS.prodMap measurable_id)
      ((measurable_matsumotoYorStop T).prodMk (measurable_shiftedBrownianPath T)),
      ←Measure.map_prod_map _ _ mS measurable_id,Measure.map_id,Measure.map_map mS
        (measurable_matsumotoYorStop T)] at h
    simpa only [Function.comp_def,Prod.map_apply,id_eq,hStop] using h
  have hSect (d : D) : P.map (fun p ↦ G (d,p)) = K d := by
    rw [show K d = _ from Kernel.comap_apply _ _ _,oyRankOneFiniteKernel_apply]
  change (oyRankedPathLaw 0 1).map (fun p ↦ (A p,F p)) =
    ((oyRankedPathLaw 0 1).map A).compProd K
  rw [oyRankedPathLaw_rankOne_eq_anchor,Measure.map_map (mA.prodMk mF) mQ,Measure.map_map mA mQ]
  change P.map (fun p ↦ (S p,F (Q p))) = (P.map S).compProd K
  simp_rw [hRead]
  change P.map (H ∘ fun p ↦ (S p,shiftedBrownianPath T p)) = _
  rw [←Measure.map_map mH (mS.prodMk (measurable_shiftedBrownianPath T)),hPair]
  apply Measure.ext
  intro u hu
  rw [Measure.map_apply mH hu,Measure.prod_apply (mH hu),Measure.compProd_apply hu]
  apply lintegral_congr
  intro d
  have md : Measurable (fun p ↦ G (d,p)) := mG.comp (measurable_const.prodMk measurable_id)
  rw [←hSect,Measure.map_apply md (measurable_prodMk_left hu)]
  rfl

end HalfSpaceKPZ.Polymer
