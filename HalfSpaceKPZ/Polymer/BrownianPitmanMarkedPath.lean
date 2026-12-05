module

public import HalfSpaceKPZ.Polymer.BrownianPitmanContinuousLaw
public import HalfSpaceKPZ.Probability.MarkedPathLaws
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation
import Mathlib.Data.Finset.Sort

/-! # The conditional terminal maximum given the observed Pitman path -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

/-- The exact joint law of the observed Pitman path through the terminal
time and the raw running-maximum mark at that time. -/
@[expose] def brownianPitmanMarkedPathLaw (T : ℝ≥0) : Measure (C(Iic T,ℝ) × ℝ) :=
  brownianPathLaw.map fun p ↦
    ((brownianPitmanGapPath p).restrict (Iic T),brownianRunningMaximum T p)

/-- The marginal law of the observed gap on the same compact interval. -/
@[expose] def brownianPitmanCompactPathLaw (T : ℝ≥0) : Measure C(Iic T,ℝ) :=
  brownianBesselThreePathLaw.map (ContinuousMap.restrict (Iic T))

private theorem measurable_markedPitmanPath (T : ℝ≥0) :
    Measurable (fun p ↦ ((brownianPitmanGapPath p).restrict (Iic T),brownianRunningMaximum T p)) :=
  (((ContinuousMap.continuous_restrict _).measurable.comp measurable_brownianPitmanGapPath).prodMk
    (measurable_brownianRunningMaximum T))

/-- Finite observations through the terminal time disintegrate the mark
with the uniform density of the final observed gap. -/
theorem map_brownianPitmanMarkedPathLaw_grid_eq {T : ℝ≥0} {n : ℕ}
    (t : Fin (n+1) → Iic T) (ht : StrictMono t) (h0 : 0 < (t 0).val)
    (hT : (t (Fin.last n)).val = T) :
    (brownianPitmanMarkedPathLaw T).map
      (fun z : C(Iic T,ℝ) × ℝ ↦ ((fun i ↦ z.1 (t i)),z.2)) =
    (((brownianPitmanCompactPathLaw T).prod volume).withDensity
      (fun z ↦ pitmanHiddenUniformDensity (z.1 ⟨T,le_rfl⟩) z.2)).map
        (fun z : C(Iic T,ℝ) × ℝ ↦ ((fun i ↦ z.1 (t i)),z.2)) := by
  let E (p : C(Iic T,ℝ)) (i : Fin (n+1)) := p (t i)
  let F (z : C(Iic T,ℝ) × ℝ) := (E z.1,z.2)
  let q (i : Fin (n+1)) := (t i).val
  have mE : Measurable E := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
  have mF : Measurable F := mE.prodMap measurable_id
  have hq : StrictMono q := ht
  have eT : t (Fin.last n) = ⟨T,le_rfl⟩ := Subtype.ext hT
  have hMarked : (brownianPitmanMarkedPathLaw T).map F =
      (volume.prod volume).withDensity (fun z ↦ pitmanGridDensity q z.1 *
        pitmanHiddenUniformDensity (z.1 (Fin.last n)) z.2) := by
    unfold brownianPitmanMarkedPathLaw
    rw [Measure.map_map mF (measurable_markedPitmanPath T)]
    have hRead : F ∘ (fun p ↦ ((brownianPitmanGapPath p).restrict (Iic T),
        brownianRunningMaximum T p)) = pitmanGridState q := by
      funext p
      refine Prod.ext rfl ?_
      change brownianRunningMaximum T p = brownianRunningMaximum (t (Fin.last n)).val p
      rw [hT]
    rw [hRead,map_brownianPitmanGridState_eq_density q hq h0]
  have hGap : (brownianPitmanCompactPathLaw T).map E = volume.withDensity (pitmanGridDensity q) := by
    unfold brownianPitmanCompactPathLaw
    rw [Measure.map_map mE (ContinuousMap.continuous_restrict _).measurable]
    exact map_brownianBesselThreePathLaw_grid q hq h0
  have hFMap : (((brownianPitmanCompactPathLaw T).prod volume).map F) =
      (volume.withDensity (pitmanGridDensity q)).prod volume := by
    rw [show F = Prod.map E id from rfl,← Measure.map_prod_map _ _ mE measurable_id,
      Measure.map_id,hGap]
  have hW : Measurable (fun z : (Fin (n+1) → ℝ) × ℝ ↦
      pitmanHiddenUniformDensity (z.1 (Fin.last n)) z.2) := by
    have mX : Measurable (fun z : (Fin (n+1) → ℝ) × ℝ ↦ z.1 (Fin.last n)) :=
      (measurable_pi_apply _).comp measurable_fst
    exact measurable_pitmanHiddenUniformDensity.comp (mX.prodMk measurable_snd)
  change (brownianPitmanMarkedPathLaw T).map F = _
  rw [hMarked,map_withDensity_comp_eq mF hFMap hW
    (fun z ↦ by change pitmanHiddenUniformDensity (z.1 (t (Fin.last n))) z.2 = _; rw [eT])]
  rw [MeasureTheory.prod_withDensity_left (measurable_pitmanGridDensity q)]
  exact withDensity_mul _ ((measurable_pitmanGridDensity q).comp measurable_fst) hW

/-- The complete observed scalar Pitman path determines the conditional law
of the terminal maximum. The mark is uniform from zero to the terminal
observed gap under this joint law. -/
theorem brownianPitmanMarkedPathLaw_eq_withDensity {T : ℝ≥0} (hT : 0 < T) :
    brownianPitmanMarkedPathLaw T =
      ((brownianPitmanCompactPathLaw T).prod volume).withDensity
        (fun z ↦ pitmanHiddenUniformDensity (z.1 ⟨T,le_rfl⟩) z.2) := by
  classical
  let D := Iic T
  let z₀ : D := ⟨0,hT.le⟩
  let R : C(ℝ≥0,ℝ) → C(D,ℝ) := ContinuousMap.restrict (Iic T)
  let μ := brownianPitmanMarkedPathLaw T
  let η := brownianPitmanCompactPathLaw T
  let W (z : C(D,ℝ) × ℝ) := pitmanHiddenUniformDensity (z.1 ⟨T,le_rfl⟩) z.2
  let ν := (η.prod volume).withDensity W
  have mR : Measurable R := (ContinuousMap.continuous_restrict _).measurable
  have m0 : MeasurableSet {z : C(D,ℝ) × ℝ | z.1 z₀ = 0} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval z₀).comp measurable_fst) measurable_const
  have hZeroQ := ae_brownianBesselThreePathLaw_zero
  have hZeroμ : ∀ᵐ z ∂μ, z.1 z₀ = 0 := by
    unfold μ brownianPitmanMarkedPathLaw
    rw [ae_map_iff (measurable_markedPitmanPath T).aemeasurable m0]
    change ∀ᵐ p ∂brownianPathLaw, brownianPitmanGapPath p 0 = 0
    rw [brownianBesselThreePathLaw,
      ae_map_iff measurable_brownianPitmanGapPath.aemeasurable
        (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)] at hZeroQ
    exact hZeroQ
  have hZeroη : ∀ᵐ p ∂η, p z₀ = 0 := by
    unfold η brownianPitmanCompactPathLaw
    rw [ae_map_iff mR.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval z₀) measurable_const)]
    exact ae_brownianBesselThreePathLaw_zero
  have hZeroν : ∀ᵐ z ∂ν, z.1 z₀ = 0 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (Measure.ae_prod_iff_ae_ae m0).mpr (hZeroη.mono fun _ h ↦ Eventually.of_forall fun _ ↦ h)
  have hμ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ..
  change μ = ν
  apply HalfSpaceKPZ.measure_eq_of_map_finset_eval_mark_eq
  intro s
  let K := insert T ((s.image Subtype.val).erase 0)
  have hKT : T ∈ K := Finset.mem_insert_self _ _
  have hKpos (u : K) : 0 < u.val := by
    rcases Finset.mem_insert.mp u.property with hu|hu
    · exact hu.symm ▸ hT
    · exact pos_iff_ne_zero.mpr (Finset.mem_erase.mp hu).1
  have hKle (u : K) : u.val ≤ T := by
    rcases Finset.mem_insert.mp u.property with hu|hu
    · exact hu.symm ▸ le_rfl
    · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hu).2
      exact hx ▸ x.property
  let n := K.card-1
  have hp : 0 < K.card := Finset.card_pos.mpr ⟨T,hKT⟩
  have hn : K.card = n+1 := by dsimp [n]; omega
  let e := K.orderIsoOfFin hn
  let t (i : Fin (n+1)) : D := ⟨(e i).val,hKle (e i)⟩
  have ht : StrictMono t := fun _ _ hij ↦ e.strictMono hij
  have ht₀ : 0 < (t 0).val := hKpos (e 0)
  have htT : (t (Fin.last n)).val = T := by
    apply le_antisymm (hKle _)
    have h := ht.monotone (Fin.le_last (e.symm (⟨T,hKT⟩ : K)))
    change (e (e.symm (⟨T,hKT⟩ : K))).val ≤ _ at h
    simpa only [e.apply_symm_apply] using h
  have hRead (i : s) (hi : i.val.val ≠ 0) : i.val.val ∈ K :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hi,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩)
  let F (z : C(D,ℝ) × ℝ) := ((fun j ↦ z.1 (t j)),z.2)
  let P (q : (Fin (n+1) → ℝ) × ℝ) : (s → ℝ) × ℝ :=
    (fun i ↦ if hi : i.val.val = 0 then 0 else q.1 (e.symm ⟨i.val.val,hRead i hi⟩),q.2)
  have mF : Measurable F :=
    (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval (t i)).comp measurable_fst).prodMk
      measurable_snd
  have mP : Measurable P := by
    apply Measurable.prodMk _ measurable_snd
    apply Measurable.of_eval
    intro i
    by_cases hi : i.val.val = 0
    · simpa only [P,dite_eq_left hi] using (measurable_const :
        Measurable (fun _ : (Fin (n+1) → ℝ) × ℝ ↦ (0:ℝ)))
    · have mI : Measurable (fun q : (Fin (n+1) → ℝ) × ℝ ↦
          q.1 (e.symm ⟨i.val.val,hRead i hi⟩)) := (measurable_pi_apply _).comp measurable_fst
      simpa only [P,dite_eq_right hi] using mI
  let A (z : C(D,ℝ) × ℝ) := (s.restrict (⇑z.1),z.2)
  have he (z : C(D,ℝ) × ℝ) (hz : z.1 z₀ = 0) : A z = (P ∘ F) z := by
    refine Prod.ext ?_ rfl
    funext i
    change z.1 i.val = if hi : i.val.val = 0 then 0 else z.1 (t (e.symm ⟨i.val.val,hRead i hi⟩))
    by_cases hi : i.val.val = 0
    · rw [dite_eq_left hi,show i.val = z₀ from Subtype.ext hi,hz]
    · rw [dite_eq_right hi]
      congr 1
      apply Subtype.ext
      show i.val.val = (e (e.symm ⟨i.val.val,hRead i hi⟩)).val
      rw [e.apply_symm_apply]
  change μ.map A = ν.map A
  rw [Measure.map_congr (hZeroμ.mono he),Measure.map_congr (hZeroν.mono he),
    ← Measure.map_map mP mF,← Measure.map_map mP mF]
  rw [map_brownianPitmanMarkedPathLaw_grid_eq t ht ht₀ htT]

end HalfSpaceKPZ.Polymer
