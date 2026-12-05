module

public import HalfSpaceKPZ.Polymer.OConnellYorRankOneFiniteKernel
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridInduction

/-! # Adjacent-rank intertwining from one to two lines -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem map_rankTwoInsertionDriver_rotation (V : Measure ℝ) [IsProbabilityMeasure V] :
    ((V.prod brownianPathLaw).prod brownianPathLaw).map
      (fun z : (ℝ × C(ℝ≥0,ℝ)) × C(ℝ≥0,ℝ) ↦
        (normalizedBrownianCenter (z.2,z.1.2),z.1.1,normalizedBrownianDifference (z.2,z.1.2))) =
      brownianPathLaw.prod (V.prod brownianPathLaw) := by
  let P := brownianPathLaw
  let Ω := C(ℝ≥0,ℝ)
  let A : (ℝ × Ω) × Ω ≃ᵐ ℝ × (Ω × Ω) := MeasurableEquiv.prodAssoc
  let B := Prod.map (id : ℝ → ℝ) (Prod.swap : Ω × Ω → Ω × Ω)
  let R (q : Ω × Ω) := (normalizedBrownianCenter q,normalizedBrownianDifference q)
  let D := Prod.map (id : ℝ → ℝ) R
  let C (q : ℝ × Ω × Ω) := (q.2.1,q.1,q.2.2)
  have hC : MeasurePreserving C (V.prod (P.prod P)) (P.prod (V.prod P)) := by
    have h₁ := (measurePreserving_prodAssoc V P P).symm (MeasurableEquiv.prodAssoc :
      (ℝ × Ω) × Ω ≃ᵐ ℝ × (Ω × Ω))
    have h₂ : MeasurePreserving (Prod.map (Prod.swap : ℝ × Ω → Ω × ℝ) (id : Ω → Ω))
        ((V.prod P).prod P) ((P.prod V).prod P) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id P)
    exact (measurePreserving_prodAssoc P V P).comp (h₂.comp h₁)
  have mR : Measurable R := measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference
  have mD : Measurable D := measurable_id.prodMap mR
  have hA : MeasurePreserving A ((V.prod P).prod P) (V.prod (P.prod P)) :=
    measurePreserving_prodAssoc V P P
  have hB : MeasurePreserving B (V.prod (P.prod P)) (V.prod (P.prod P)) :=
    (MeasurePreserving.id V).prod Measure.measurePreserving_swap
  have hD : (V.prod (P.prod P)).map D = V.prod (P.prod P) := by
    rw [show D = Prod.map id R from rfl,←Measure.map_prod_map _ _ measurable_id mR,
      Measure.map_id,show (P.prod P).map R = _ from map_normalizedBrownianCenter_difference]
  change ((V.prod P).prod P).map (C ∘ D ∘ B ∘ A) = _
  rw [←Measure.map_map hC.measurable (mD.comp (hB.measurable.comp A.measurable)),
    ←Measure.map_map mD (hB.measurable.comp A.measurable),
    ←Measure.map_map hB.measurable A.measurable,hA.map_eq,hB.map_eq,hD,hC.map_eq]

/-- The actual finite-start one-line Brownian path kernel and the
Whittaker link give the exact mixed transition from one to two lines. -/
theorem oyGiventalMixedStepLaw_rankTwo : OYGiventalMixedStepLaw 0 oyRankOneFiniteKernel := by
  intro T hT z
  let _ : IsMarkovKernel oyRankOneFiniteKernel := isMarkovKernel_oyRankOneFiniteKernel
  let c := brownianTodaRankTwoCenter z
  let x := brownianTodaRankTwoRelative z
  have hz : oyRankTwoRow c x = z := oyRankTwoRowEquiv.apply_symm_apply z
  rw [←hz,oyGiventalMixedStep_apply_eq_map,oyGiventalUpperTransition_apply 0 hT,
    map_oyRankTwoHiddenKernel_compProd_rankOneFiniteKernel]
  let P := brownianPathLaw
  let V := oyRankTwoHiddenKernel x
  let Ω := C(ℝ≥0,ℝ)
  let Y (q : ℝ × Ω) := oyRankOneFiniteDriver (c+q.1) q.2
  let A := oyGiventalFiniteInsertionEndpoint 0 T (oyRankTwoRow c x)
  let W := oyRankTwoWhittakerStep T c x
  let F (q : (ℝ × Ω) × Ω) :=
    (normalizedBrownianCenter (q.2,q.1.2),q.1.1,normalizedBrownianDifference (q.2,q.1.2))
  have mY : Measurable Y := measurable_oyRankOneFiniteDriver.comp
    ((measurable_fst.const_add _).prodMk measurable_snd)
  have mSec : Measurable (fun q : (Fin 1 → C(ℝ,ℝ)) × Ω ↦ (oyRankTwoRow c x,q)) :=
    measurable_const.prodMk measurable_id
  have mA : Measurable A := (measurable_oyGiventalInsertionEndpoint_joint 0 T).comp mSec
  have mF : Measurable F := by
    have mP : Measurable (fun q : (ℝ × Ω) × Ω ↦ (q.2,q.1.2)) :=
      measurable_snd.prodMk measurable_fst.snd
    exact (measurable_normalizedBrownianCenter.comp mP).prodMk
      (measurable_fst.fst.prodMk (measurable_normalizedBrownianDifference.comp mP))
  have mW : Measurable W := by
    let C (q : Ω × (ℝ × Ω)) := c+(Real.sqrt 2)⁻¹*q.1 T
    let X (q : Ω × (ℝ × Ω)) := oyRankTwoCarrierStep T x q.2.1 q.2.2
    have mC : Measurable C := (((ContinuousMap.measurable_eval T).comp measurable_fst).const_mul _).const_add _
    have mX : Measurable X := (measurable_oyRankTwoCarrierStep T x).comp measurable_snd
    exact (oyRankTwoRowEquiv.measurable.comp (mC.prodMk mX.fst)).prodMk
      (Measurable.of_eval fun _ ↦ mC.add mX.snd)
  let _ : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  have hz₀ : ∀ᵐ q : (ℝ × Ω) × Ω ∂(V.prod P).prod P, q.1.2 0 = 0 ∧ q.2 0 = 0 := by
    have m₁ : Measurable (fun q : (ℝ × Ω) × Ω ↦ q.1.2 0) :=
      (ContinuousMap.measurable_eval _).comp measurable_fst.snd
    have m₂ : Measurable (fun q : (ℝ × Ω) × Ω ↦ q.2 0) :=
      (ContinuousMap.measurable_eval _).comp measurable_snd
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun m₁ measurable_const).inter (measurableSet_eq_fun m₂ measurable_const))).2
    have h₁ : ∀ᵐ q : ℝ × Ω ∂V.prod P, q.2 0 = 0 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        ((ContinuousMap.measurable_eval _).comp (measurable_snd : Measurable (Prod.snd : ℝ × Ω → Ω)))
        measurable_const)).2
      exact ae_of_all _ fun _ ↦ isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero
    filter_upwards [h₁] with q hq
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp
    exact ⟨hq,hp⟩
  have hEq : A ∘ Prod.map Y (id : Ω → Ω) =ᵐ[(V.prod P).prod P] W ∘ F := by
    filter_upwards [hz₀] with q hq
    exact oyGiventalFiniteInsertionEndpoint_rankTwo c x q.1.1 q.2 q.1.2 hq.2 hq.1
  have hProd : ((V.prod P).prod P).map (Prod.map Y (id : Ω → Ω)) = ((V.prod P).map Y).prod P := by
    rw [←Measure.map_prod_map _ _ mY measurable_id,Measure.map_id]
  change (((V.prod P).map Y).prod P).map A = _
  rw [←hProd,Measure.map_map mA (mY.prodMap measurable_id),
    Measure.map_congr hEq,←Measure.map_map mW mF,map_rankTwoInsertionDriver_rotation V]
  exact map_oyRankTwoWhittakerStep hT c x

end HalfSpaceKPZ.Polymer
