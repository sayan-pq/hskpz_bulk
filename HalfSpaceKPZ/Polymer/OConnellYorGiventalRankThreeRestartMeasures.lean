module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEntranceCoupling
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEntranceSample
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridInduction
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Conditional marginals of a coupled width-three restart -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

abbrev OYRankThreeRestartDrivers := (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) × C(ℝ≥0,ℝ)

/-- Law of the orthogonal centre and relative drivers for the two-line
lower row, and the independent driver inserted above it. -/
@[expose] def oyRankThreeRestartDriverLaw : Measure OYRankThreeRestartDrivers :=
  (brownianPathLaw.prod brownianPathLaw).prod brownianPathLaw

instance : IsProbabilityMeasure oyRankThreeRestartDriverLaw := by
  unfold oyRankThreeRestartDriverLaw
  infer_instance

abbrev OYRankThreeRestartSample := OYRankThreeInitialSamples × OYRankThreeRestartDrivers

/-- Sample both initial triangles and restart them with the same noises. -/
@[expose] def oyRankThreeRestartRows (T : ℝ≥0) (p : OYGiventalRows 1) (z : OYRankThreeRestartSample) :
    OYGiventalRows 1 × OYGiventalRows 1 :=
  (oyRankThreeRestartFromTriangle T p.1 p.2 z.1.1 z.2.1.1 z.2.1.2 z.2.2,
    oyRankThreeRestartFromTriangle T p.1 z.1.2.1 z.1.2.2 z.2.1.1 z.2.1.2 z.2.2)

theorem measurable_oyRankThreeRestartRows (T : ℝ≥0) :
    Measurable (fun p : OYGiventalRows 1 × OYRankThreeRestartSample ↦ oyRankThreeRestartRows T p.1 p.2) := by
  let D := OYGiventalRows 1 × OYRankThreeRestartSample
  let Y := Fin 2 → C(ℝ,ℝ)
  let R (p : D) : (Fin 3 → ℝ) × (Y × C(ℝ≥0,ℝ)) :=
    (p.1.1,(oyRankTwoFinitePathFromRows (p.1.2,p.2.1.1) p.2.2.1,p.2.2.2))
  let S (p : D) : (Fin 3 → ℝ) × (Y × C(ℝ≥0,ℝ)) :=
    (p.1.1,(oyRankTwoFinitePathFromRows p.2.1.2 p.2.2.1,p.2.2.2))
  have mR : Measurable R := measurable_fst.fst.prodMk ((measurable_oyRankTwoFinitePathFromRows.comp
    ((measurable_fst.snd.prodMk measurable_snd.fst.fst).prodMk measurable_snd.snd.fst)).prodMk
      measurable_snd.snd.snd)
  have mS : Measurable S := measurable_fst.fst.prodMk ((measurable_oyRankTwoFinitePathFromRows.comp
    (measurable_snd.fst.snd.prodMk measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd)
  exact ((measurable_oyGiventalInsertionEndpoint_joint 1 T).comp mR).prodMk
    ((measurable_oyGiventalInsertionEndpoint_joint 1 T).comp mS)

private theorem map_rankThree_initialFirst (p : OYGiventalRows 1) :
    ((oyRankThreeInitialKernel p).prod oyRankThreeRestartDriverLaw).map
      (fun z : OYRankThreeRestartSample ↦ ((z.1.1,z.2.1),z.2.2)) =
      (((oyGiventalRankHiddenKernel 0 p.2).prod (brownianPathLaw.prod brownianPathLaw)).prod brownianPathLaw) := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
  rw [oyRankThreeInitialKernel_apply,oyRankThreeInitialCoupling,oyRankThreeRestartDriverLaw]
  let Z := Fin 1 → ℝ
  let D := C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)
  let M := (oyGiventalRankHiddenKernel 0 p.2).prod (oyRankThreeHiddenTriangle p.1)
  let N := (brownianPathLaw.prod brownianPathLaw).prod brownianPathLaw
  let m (z : OYRankThreeRestartSample) : Z × (D × C(ℝ≥0,ℝ)) := (z.1.1,z.2)
  let R : Z × (D × C(ℝ≥0,ℝ)) ≃ᵐ (Z × D) × C(ℝ≥0,ℝ) := MeasurableEquiv.prodAssoc.symm
  have mm : Measurable m := measurable_fst.fst.prodMk measurable_snd
  change (M.prod N).map (R ∘ m) = _
  rw [← Measure.map_map R.measurable mm]
  have hm : (M.prod N).map m = (M.map Prod.fst).prod N := by
    have hm' : m = Prod.map Prod.fst id := by funext z; rfl
    rw [hm']
    simpa only [Measure.map_id] using (Measure.map_prod_map M N measurable_fst measurable_id).symm
  rw [hm]
  change ((M.fst).prod N).map R = _
  rw [Measure.fst_prod]
  exact (measurePreserving_prodAssoc (oyGiventalRankHiddenKernel 0 p.2)
    (brownianPathLaw.prod brownianPathLaw) brownianPathLaw).symm.map_eq

private theorem map_rankThree_initialSecond (p : OYGiventalRows 1) :
    ((oyRankThreeInitialKernel p).prod oyRankThreeRestartDriverLaw).map
      (fun z : OYRankThreeRestartSample ↦ ((z.1.2,z.2.1),z.2.2)) =
      (((oyRankThreeHiddenTriangle p.1).prod (brownianPathLaw.prod brownianPathLaw)).prod brownianPathLaw) := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
  rw [oyRankThreeInitialKernel_apply,oyRankThreeInitialCoupling,oyRankThreeRestartDriverLaw]
  let Z := (Fin 2 → ℝ) × (Fin 1 → ℝ)
  let D := C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)
  let M := (oyGiventalRankHiddenKernel 0 p.2).prod (oyRankThreeHiddenTriangle p.1)
  let N := (brownianPathLaw.prod brownianPathLaw).prod brownianPathLaw
  let m (z : OYRankThreeRestartSample) : Z × (D × C(ℝ≥0,ℝ)) := (z.1.2,z.2)
  let R : Z × (D × C(ℝ≥0,ℝ)) ≃ᵐ (Z × D) × C(ℝ≥0,ℝ) := MeasurableEquiv.prodAssoc.symm
  have mm : Measurable m := measurable_fst.snd.prodMk measurable_snd
  change (M.prod N).map (R ∘ m) = _
  rw [← Measure.map_map R.measurable mm]
  have hm : (M.prod N).map m = (M.map Prod.snd).prod N := by
    have hm' : m = Prod.map Prod.snd id := by funext z; rfl
    rw [hm']
    simpa only [Measure.map_id] using (Measure.map_prod_map M N measurable_snd measurable_id).symm
  rw [hm]
  change (M.snd.prod N).map R = _
  rw [Measure.snd_prod]
  exact (measurePreserving_prodAssoc (oyRankThreeHiddenTriangle p.1)
    (brownianPathLaw.prod brownianPathLaw) brownianPathLaw).symm.map_eq

private theorem map_rankThree_middlePath_from_branched (x : Fin 3 → ℝ) :
    ((oyRankThreeHiddenTriangle x).prod (brownianPathLaw.prod brownianPathLaw)).map
      (fun p ↦ oyRankTwoFinitePathFromRows p.1 p.2) =
      ((oyGiventalRankHiddenKernel 1 x).compProd oyRankTwoFinitePathKernel).snd := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 1
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  let F := fun p : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) × (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) ↦ oyRankTwoFinitePathFromRows p.1 p.2
  have mF : Measurable F := measurable_oyRankTwoFinitePathFromRows
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf mF,Measure.snd,lintegral_map mf measurable_snd,
    lintegral_prod (fun p ↦ f (F p)) (mf.comp mF).aemeasurable,oyRankThreeHiddenTriangle]
  have mG : Measurable (fun z ↦ ∫⁻ w, f (F (z,w)) ∂brownianPathLaw.prod brownianPathLaw) :=
    (mf.comp mF).lintegral_prod_right'
  have mH : Measurable (fun a : (Fin 2 → ℝ) × (Fin 2 → C(ℝ,ℝ)) ↦ f a.2) := mf.comp measurable_snd
  rw [Measure.lintegral_compProd mG,Measure.lintegral_compProd mH]
  apply lintegral_congr
  intro y
  rw [oyRankTwoFinitePathKernel_apply]
  let A := fun p : (Fin 1 → ℝ) × (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) ↦ oyRankTwoFinitePathFromRows (y,p.1) p.2
  have mA : Measurable A := mF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_map mf mA,lintegral_prod (fun p ↦ f (A p)) (mf.comp mA).aemeasurable]

/-- With the lower row fixed to its actual value, the first endpoint of
the coupling is the exact two-row restart. -/
theorem oyRankThreeRestartRows_fst (T : ℝ≥0) (p : OYGiventalRows 1) :
    ((oyRankThreeInitialKernel p).prod oyRankThreeRestartDriverLaw).map
      (fun z ↦ (oyRankThreeRestartRows T p z).1) =
      oyGiventalEndpointStep 1 oyRankTwoFinitePathKernel T p := by
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  let f := fun r : (Fin 1 → ℝ) × (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) ↦ oyRankTwoFinitePathFromRows (p.2,r.1) r.2
  have mf : Measurable f := measurable_oyRankTwoFinitePathFromRows.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  let I := oyGiventalFiniteInsertionEndpoint 1 T p.1
  let m (z : OYRankThreeRestartSample) := ((z.1.1,z.2.1),z.2.2)
  have mm : Measurable m := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  let M := ((oyGiventalRankHiddenKernel 0 p.2).prod (brownianPathLaw.prod brownianPathLaw))
  have hm : Measurable (Prod.map f (id : C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ))) := mf.prodMap measurable_id
  change ((oyRankThreeInitialKernel p).prod oyRankThreeRestartDriverLaw).map (I ∘ Prod.map f id ∘ m) = _
  rw [← Measure.map_map (measurable_oyGiventalInsertionEndpoint 1 T p.1) (hm.comp mm),
    ← Measure.map_map hm mm,map_rankThree_initialFirst,
    ← Measure.map_prod_map M brownianPathLaw mf measurable_id,Measure.map_id,
    oyGiventalEndpointStep_apply,oyRankTwoFinitePathKernel_apply]

/-- With the lower row and bottom coordinate sampled from the upper
row, the other endpoint is the exact mixed adjacent-rank restart. -/
theorem oyRankThreeRestartRows_snd (T : ℝ≥0) (p : OYGiventalRows 1) :
    ((oyRankThreeInitialKernel p).prod oyRankThreeRestartDriverLaw).map
      (fun z ↦ (oyRankThreeRestartRows T p z).2) =
      oyGiventalMixedStep 1 oyRankTwoFinitePathKernel T p.1 := by
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  let f := fun r : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) × (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) ↦ oyRankTwoFinitePathFromRows r.1 r.2
  have mf : Measurable f := measurable_oyRankTwoFinitePathFromRows
  let I := oyGiventalFiniteInsertionEndpoint 1 T p.1
  let m (z : OYRankThreeRestartSample) := ((z.1.2,z.2.1),z.2.2)
  have mm : Measurable m := (measurable_fst.snd.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  let M := ((oyRankThreeHiddenTriangle p.1).prod (brownianPathLaw.prod brownianPathLaw))
  have hm : Measurable (Prod.map f (id : C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ))) := mf.prodMap measurable_id
  change ((oyRankThreeInitialKernel p).prod oyRankThreeRestartDriverLaw).map (I ∘ Prod.map f id ∘ m) = _
  rw [← Measure.map_map (measurable_oyGiventalInsertionEndpoint 1 T p.1) (hm.comp mm),
    ← Measure.map_map hm mm,map_rankThree_initialSecond,
    ← Measure.map_prod_map M brownianPathLaw mf measurable_id,Measure.map_id,
    map_rankThree_middlePath_from_branched,oyGiventalMixedStep_apply_eq_map]

end HalfSpaceKPZ.Polymer
