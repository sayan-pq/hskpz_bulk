module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFinitePaths
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalLowerPathReadout
import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridStep
import HalfSpaceKPZ.Probability.KernelHistoryProjection

/-! # The hidden link conditional on the stopped two-line path -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

private def oyRankTwoPathReadout (p : Fin 2 → C(Ioi (0:ℝ),ℝ)) (i : Fin 2) (s : Ioi (0:ℝ)) : ℝ :=
  p i s

private theorem measurable_oyRankTwoPathReadout : Measurable oyRankTwoPathReadout :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun s ↦
    (ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)

private theorem generates_oyRankTwoPathReadout :
    MeasurableSpace.comap oyRankTwoPathReadout inferInstance =
      (inferInstance : MeasurableSpace (Fin 2 → C(Ioi (0:ℝ),ℝ))) := by
  unfold oyRankTwoPathReadout
  rw [MeasurableSpace.comap_process_pi]
  change (⨆ i : Fin 2, MeasurableSpace.comap (fun (p : Fin 2 → C(Ioi (0:ℝ),ℝ)) s ↦ p i s)
    inferInstance) = ⨆ i : Fin 2, MeasurableSpace.comap (fun p ↦ p i) inferInstance
  congr 1
  funext i
  rw [MeasurableSpace.comap_process_pi,ContinuousMap.measurableSpace_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp,Function.comp_def]

/-- The lower one-line value in the independent-driver representation. -/
@[expose] def oyRankTwoEntranceLower (T : ℝ≥0) (q : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) (_ : Fin 1) : ℝ :=
  (√2)⁻¹*q.1 T+q.2 T/√2

theorem measurable_oyRankTwoEntranceLower (T : ℝ≥0) : Measurable (oyRankTwoEntranceLower T) :=
  Measurable.of_eval fun _ ↦
    (((ContinuousMap.measurable_eval T).comp measurable_fst).const_mul _).add
      (((ContinuousMap.measurable_eval T).comp measurable_snd).div_const _)

private theorem ae_oyRankTwoEntranceLower_eq (a : ℝ) (ha : 0 < a) :
    oyGiventalObservedLower 0 a =ᵐ[oyBrownianLaw]
      oyRankTwoEntranceLower a.toNNReal ∘ oyRankTwoDriverPaths := by
  filter_upwards [ae_oyRankTwoDriverPaths_eq_coordinates] with ω h
  funext i
  have hi : i = 0 := Fin.eq_zero _
  subst i
  let f (j : ℕ) := oyBrownianLines ω (j+1)
  have hF : oyGiventalObservedLower 0 a ω 0 = oyBrownianLines ω 1 a := by
    change oyRankedLogPartition 0 1 f 0 a = _
    rw [oyRankedLogPartition_top 0 1 _ ha.le,oyPartition_zero,log_exp,one_mul]
    change oyBrownianLines ω 1 a-oyBrownianLines ω 1 0 = _
    rw [show oyBrownianLines ω 1 0 = 0 from twoSidedBrownianPath_zero _,sub_zero]
  have hC := (h a.toNNReal).1
  have hGap := (h a.toNNReal).2
  rw [Real.coe_toNNReal _ ha.le] at hC hGap
  change (oyBrownianLines ω 1 a-oyBrownianLines ω 0 a)/2 =
    (oyRankTwoDriverPaths ω).2 a.toNNReal/√2 at hGap
  change oyGiventalObservedLower 0 a ω 0 =
    (√2)⁻¹*(oyRankTwoDriverPaths ω).1 a.toNNReal+(oyRankTwoDriverPaths ω).2 a.toNNReal/√2
  rw [hF,mul_comm ((√2)⁻¹),←div_eq_mul_inv]
  linarith

/-- The actual hidden lower state conditioned on the continuous stopped
ranked path is exactly the normalized Whittaker link at its endpoint. -/
theorem map_oyRankTwoEntrancePast_hidden {a : ℝ} (ha : 0 < a) :
    let A := oyGiventalLowerPast (n := 1) ha
    let S := A ∘ oyRankTwoEntrancePaths
    let e (p : Fin 2 → C(Ioi (0:ℝ),ℝ)) (i : Fin 2) := p i ⟨a,ha⟩
    let P := brownianPathLaw.prod brownianPathLaw
    P.map (fun p ↦ (S p,oyRankTwoEntranceLower a.toNNReal p)) =
      (P.map S).compProd ((oyGiventalRankHiddenKernel 0).comap e
        (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))) := by
  intro A S e P
  let D := Fin 2 → C(Ioi (0:ℝ),ℝ)
  let E := oyRankTwoPathReadout
  let J := Prod.map E (id : (Fin 1 → ℝ) → (Fin 1 → ℝ))
  let K := oyGiventalRankHiddenKernel 0
  let H := Ioc (0:ℝ) a → Fin 2 → ℝ
  let h (p : H) := p ⟨a,ha,le_rfl⟩
  let e' (p : Fin 2 → Ioi (0:ℝ) → ℝ) (i : Fin 2) := p i ⟨a,ha⟩
  let F (p : H) (i : Fin 2) (s : Ioi (0:ℝ)) :=
    p ⟨min a s.val,lt_min ha s.property,min_le_left _ _⟩ i
  let U := oyGiventalObservedPast 0 (t := a)
  let L := oyGiventalObservedLower 0 a
  let R := oyRankedPath 1 1 ∘ oyBrownianLines
  have mE : Measurable E := measurable_oyRankTwoPathReadout
  have mJ : Measurable J := mE.prodMap measurable_id
  have mH : Measurable h := measurable_pi_apply _
  have me' : Measurable e' := Measurable.of_eval fun i ↦
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have mF : Measurable F := Measurable.of_eval fun i ↦ Measurable.of_eval fun s ↦
    (measurable_pi_apply i).comp (measurable_pi_apply
      (⟨min a s.val,lt_min ha s.property,min_le_left _ _⟩ : Ioc (0:ℝ) a))
  have mU : Measurable U := Measurable.of_eval fun s ↦ measurable_oyGiventalObservedUpper 0 s.property.1
  have mL : Measurable L := measurable_oyGiventalObservedLower 0 ha
  have mA : Measurable A := measurable_oyGiventalLowerPast 1 ha
  have mS : Measurable S := mA.comp measurable_oyRankTwoEntrancePaths
  have mY := measurable_oyRankTwoEntranceLower a.toNNReal
  have mK : Measurable (fun p : D ↦ e p) := me'.comp mE
  have hRead : E ∘ A ∘ R = F ∘ U := rfl
  let _ : IsMarkovKernel K := isMarkovKernel_oyGiventalRankHiddenKernel 0
  let K' := K.comap e' me'
  let _ : IsMarkovKernel K' := inferInstance
  have hK : K'.comap F mF = K.comap h mH := by
    ext1 p
    rw [Kernel.comap_apply,Kernel.comap_apply,Kernel.comap_apply]
    unfold e' F h
    simp only [min_self]
  have hLaw := congrArg (Measure.map (Prod.map F (id : (Fin 1 → ℝ) → (Fin 1 → ℝ))))
    (actualOYRankedGiventalFilter_rankTwo a ha)
  change (oyBrownianLaw.map (fun p ↦ (U p,L p))).map (Prod.map F id) =
    ((oyBrownianLaw.map U).compProd (K.comap h mH)).map (Prod.map F id) at hLaw
  rw [←hK,map_compProd_comap_history _ _ _ mF,Measure.map_map (mF.prodMap measurable_id) (mU.prodMk mL),
    Measure.map_map mF mU,←hRead] at hLaw
  have hRead' : (fun p ↦ ((E ∘ A ∘ R) p,L p)) =ᵐ[oyBrownianLaw]
      (fun p ↦ (E (S p),oyRankTwoEntranceLower a.toNNReal p)) ∘ oyRankTwoDriverPaths := by
    filter_upwards [ae_oyRankTwoEntrancePaths_eq,ae_oyRankTwoEntranceLower_eq a ha] with ω hR hL
    exact Prod.ext (congrArg (E ∘ A) hR) hL
  have hMarg : E ∘ A ∘ R =ᵐ[oyBrownianLaw] (E ∘ S) ∘ oyRankTwoDriverPaths := by
    filter_upwards [ae_oyRankTwoEntrancePaths_eq] with ω hR
    exact congrArg (E ∘ A) hR
  have mObs : Measurable (fun p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦
      (E (S p),oyRankTwoEntranceLower a.toNNReal p)) := (mE.comp mS).prodMk mY
  change oyBrownianLaw.map (fun p ↦ ((E ∘ A ∘ R) p,L p)) =
    (oyBrownianLaw.map (E ∘ A ∘ R)).compProd K' at hLaw
  rw [Measure.map_congr hRead',Measure.map_congr hMarg,
    ←Measure.map_map mObs measurable_oyRankTwoDriverPaths,
    ←Measure.map_map (mE.comp mS) measurable_oyRankTwoDriverPaths,
    map_oyBrownianLaw_rankTwoDriverPaths] at hLaw
  have hGen : MeasurableSpace.comap J inferInstance = (inferInstance : MeasurableSpace (D × (Fin 1 → ℝ))) := by
    change MeasurableSpace.comap J (MeasurableSpace.comap Prod.fst inferInstance ⊔
      MeasurableSpace.comap Prod.snd inferInstance) = _
    rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_comp,MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (E ∘ Prod.fst) inferInstance ⊔
      MeasurableSpace.comap Prod.snd inferInstance = _
    rw [←MeasurableSpace.comap_comp,generates_oyRankTwoPathReadout]
    rfl
  let μ := P.map (fun p ↦ (S p,oyRankTwoEntranceLower a.toNNReal p))
  let ν := (P.map S).compProd (K.comap e mK)
  have hProj : μ.map J = ν.map J := by
    change (P.map (fun p ↦ (S p,oyRankTwoEntranceLower a.toNNReal p))).map J = _
    change _ = ((P.map S).compProd (K'.comap E mE)).map (Prod.map E id)
    rw [map_compProd_comap_history _ _ _ mE,Measure.map_map mE mS,Measure.map_map mJ (mS.prodMk mY)]
    exact hLaw
  change μ = ν
  ext u hu
  have hu' : MeasurableSet[MeasurableSpace.comap J inferInstance] u := hGen.symm ▸ hu
  obtain ⟨v,hv,rfl⟩ := (MeasurableSpace.measurableSet_comap (f := J)).mp hu'
  rw [←Measure.map_apply mJ hv,hProj,Measure.map_apply mJ hv]

end HalfSpaceKPZ.Polymer
