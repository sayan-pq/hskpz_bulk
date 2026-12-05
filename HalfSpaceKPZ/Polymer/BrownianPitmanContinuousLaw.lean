module

public import HalfSpaceKPZ.Polymer.BrownianPitmanFiniteGrid
public import HalfSpaceKPZ.Polymer.BrownianTwoLineMelon
import HalfSpaceKPZ.Probability.PathLaws
public import HalfSpaceKPZ.Probability.BrownianBridgeDensity

/-! # Continuous rank-two Pitman and Dyson laws -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

theorem continuous_brownianRunningMaximum (p : C(ℝ≥0,ℝ)) :
    Continuous (fun t ↦ brownianRunningMaximum t p) := by
  have he (t : ℝ≥0) : (fun v : ℝ≥0 ↦ t*v) '' Icc 0 1 = Icc 0 t := by
    ext q
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨zero_le,by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv.2 (zero_le : 0 ≤ t)⟩
    · intro hq
      by_cases ht : t = 0
      · have h₀ := le_antisymm (hq.2.trans_eq ht) zero_le
        exact ⟨0,⟨zero_le,zero_le⟩,by change t*0 = q; rw [mul_zero,h₀]⟩
      · have hp : 0 < t := pos_iff_ne_zero.mpr ht
        refine ⟨q/t,⟨zero_le,(div_le_one hp).mpr hq.2⟩,?_⟩
        change t*(q/t) = q
        rw [mul_comm,div_mul_cancel₀ _ ht]
  have hForm : (fun t ↦ brownianRunningMaximum t p) =
      fun t ↦ sSup ((fun v : ℝ≥0 ↦ p (t*v)) '' Icc 0 1) := by
    funext t
    rw [brownianRunningMaximum,← he t,image_image]
  rw [hForm]
  apply isCompact_Icc.continuous_sSup
  exact p.continuous.comp (continuous_fst.mul continuous_snd)

theorem continuous_brownianPitmanGap (p : C(ℝ≥0,ℝ)) :
    Continuous (fun t ↦ brownianPitmanGap t p) :=
  ((continuous_brownianRunningMaximum p).const_mul 2).sub p.continuous

/-- The scalar Pitman transform regarded as a continuous path. -/
@[expose] def brownianPitmanGapPath (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t ↦ brownianPitmanGap t p,continuous_brownianPitmanGap p⟩

theorem measurable_brownianPitmanGapPath : Measurable brownianPitmanGapPath :=
  ContinuousMap.measurable_iff_eval.mpr measurable_brownianPitmanGap

/-- The continuous gap law with the BES(3) entrance and transition densities. -/
@[expose] def brownianBesselThreePathLaw : Measure C(ℝ≥0,ℝ) :=
  brownianPathLaw.map brownianPitmanGapPath

instance : IsProbabilityMeasure brownianBesselThreePathLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_brownianPitmanGapPath.aemeasurable).2 inferInstance

theorem ae_brownianBesselThreePathLaw_zero : ∀ᵐ p ∂brownianBesselThreePathLaw, p 0 = 0 := by
  unfold brownianBesselThreePathLaw
  rw [ae_map_iff measurable_brownianPitmanGapPath.aemeasurable]
  · exact isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero.mono fun p hp ↦ by
      change brownianPitmanGap 0 p = 0
      simp only [brownianPitmanGap,brownianRunningMaximum,Icc_self,image_singleton,csSup_singleton,hp,mul_zero,sub_zero]
  · exact measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const

theorem map_brownianBesselThreePathLaw_grid {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (ht : StrictMono t) (h0 : 0 < t 0) :
    brownianBesselThreePathLaw.map (fun p i ↦ p (t i)) = volume.withDensity (pitmanGridDensity t) := by
  have mE : Measurable (fun (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) ↦ p (t i)) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
  rw [brownianBesselThreePathLaw,Measure.map_map mE measurable_brownianPitmanGapPath]
  exact map_brownianPitmanGrid_eq_density t ht h0

/-- The exact positive-time density product and the initial zero value
uniquely determine a probability law on continuous paths. -/
theorem brownianBesselThreePathLaw_unique (μ : Measure C(ℝ≥0,ℝ)) [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ p ∂μ, p 0 = 0)
    (h : ∀ (n : ℕ) (t : Fin (n+1) → ℝ≥0), StrictMono t → 0 < t 0 →
      μ.map (fun p i ↦ p (t i)) = volume.withDensity (pitmanGridDensity t)) :
    μ = brownianBesselThreePathLaw := by
  classical
  let ν := brownianBesselThreePathLaw
  have hν0 : ∀ᵐ p ∂ν, p 0 = 0 := ae_brownianBesselThreePathLaw_zero
  apply measure_eq_of_map_finset_eval_eq μ ν
  intro s
  let S := s.erase 0
  let eS (p : C(ℝ≥0,ℝ)) (i : S) := p i.val
  have meS : Measurable eS := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval i.val
  have hS : μ.map eS = ν.map eS := by
    cases hk : S.card with
    | zero =>
        have hS0 : S = ∅ := Finset.card_eq_zero.mp hk
        have hU : IsEmpty S := by rw [hS0]; infer_instance
        let : Unique (S → ℝ) := uniqueOfSubsingleton (fun _ ↦ 0)
        have hμ : IsProbabilityMeasure (μ.map eS) := (Measure.isProbabilityMeasure_map_iff meS.aemeasurable).2 inferInstance
        have hν : IsProbabilityMeasure (ν.map eS) := (Measure.isProbabilityMeasure_map_iff meS.aemeasurable).2 inferInstance
        ext V mV
        by_cases hv : default ∈ V
        · have hv' : V = univ := eq_univ_of_forall fun x ↦ Subsingleton.elim x default ▸ hv
          rw [hv',measure_univ,measure_univ]
        · have hv' : V = ∅ := eq_empty_iff_forall_notMem.mpr fun x ↦ Subsingleton.elim x default ▸ hv
          rw [hv',measure_empty,measure_empty]
    | succ n =>
        let e := S.orderIsoOfFin hk
        let t (i : Fin (n+1)) : ℝ≥0 := (e i).val
        have ht : StrictMono t := fun i j hij ↦ e.strictMono hij
        have ht0 : 0 < t 0 := pos_iff_ne_zero.mpr (Finset.mem_erase.mp (e 0).property).1
        have hT : μ.map (fun p i ↦ p (t i)) = ν.map (fun p i ↦ p (t i)) :=
          (h n t ht ht0).trans (map_brownianBesselThreePathLaw_grid t ht ht0).symm
        let P (x : Fin (n+1) → ℝ) (i : S) := x (e.symm i)
        have mP : Measurable P := Measurable.of_eval fun i ↦ measurable_pi_apply (e.symm i)
        have mT : Measurable (fun (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) ↦ p (t i)) :=
          Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
        have he : P ∘ (fun (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) ↦ p (t i)) = eS := by
          funext p i
          change p ((e (e.symm i)).val) = p i.val
          rw [e.apply_symm_apply]
        rw [← he,← Measure.map_map mP mT,← Measure.map_map mP mT,hT]
  let P (x : S → ℝ) (i : s) := if hi : i.val ≠ 0 then x ⟨i.val,Finset.mem_erase.mpr ⟨hi,i.property⟩⟩ else 0
  have mP : Measurable P := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i.val ≠ 0
    · simpa only [P,dite_eq_left hi] using measurable_pi_apply (⟨i.val,Finset.mem_erase.mpr ⟨hi,i.property⟩⟩ : S)
    · simpa only [P,dite_eq_right hi] using (measurable_const : Measurable (fun _ : S → ℝ ↦ (0:ℝ)))
  let e (p : C(ℝ≥0,ℝ)) (i : s) := p i.val
  have he (p : C(ℝ≥0,ℝ)) (hp : p 0 = 0) : e p = (P ∘ eS) p := by
    funext i
    by_cases hi : i.val ≠ 0
    · simp only [P,Function.comp_apply,dite_eq_left hi,e,eS]
    · simp only [P,Function.comp_apply,dite_eq_right hi,e]
      rwa [not_not.mp hi]
  change μ.map e = ν.map e
  rw [Measure.map_congr (h0.mono he),Measure.map_congr (hν0.mono he),
    ← Measure.map_map mP meS,← Measure.map_map mP meS,hS]

/-- Recombine a continuous center and gap into an ascending two-line path. -/
@[expose] def centerGapConfigurationPath (q : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : C(ℝ≥0,Fin 2 → ℝ) :=
  ⟨fun t ↦ brownianCenterGapConfig (q.1 t) (q.2 t),continuous_pi (by
    rw [Fin.forall_fin_two]
    exact ⟨(q.1.continuous.sub q.2.continuous).div_const _,
      (q.1.continuous.add q.2.continuous).div_const _⟩)⟩

theorem measurable_centerGapConfigurationPath : Measurable centerGapConfigurationPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  have m₁ := (ContinuousMap.measurable_eval t).comp
    (measurable_fst : Measurable (Prod.fst : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)))
  have m₂ := (ContinuousMap.measurable_eval t).comp
    (measurable_snd : Measurable (Prod.snd : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)))
  rw [Fin.forall_fin_two]
  exact ⟨(m₁.sub m₂).div_const _,(m₁.add m₂).div_const _⟩

/-- The continuous rank-two Dyson law with a coalesced start, obtained from
the independent Brownian center and the continuous BES(3) gap. -/
@[expose] def brownianTwoLineDysonPathLaw : Measure C(ℝ≥0,Fin 2 → ℝ) :=
  (brownianPathLaw.prod brownianBesselThreePathLaw).map centerGapConfigurationPath

/-- The continuous realization of the actual ascending two-line tropical melon. -/
@[expose] def brownianTwoLineMelonPath (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : C(ℝ≥0,Fin 2 → ℝ) :=
  centerGapConfigurationPath (normalizedBrownianCenter p,brownianPitmanGapPath (normalizedBrownianDifference p))

theorem brownianTwoLineMelonPath_apply (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    brownianTwoLineMelonPath p t = brownianTwoLineMelonConfig t p :=
  (brownianTwoLineMelonConfig_eq_center_gap t p).symm

/-- The full continuous path law of the actual rank-two tropical melon is
the Brownian Dyson law from the coalesced starting point. -/
theorem map_brownianTwoLineMelonPath_eq_dyson :
    (brownianPathLaw.prod brownianPathLaw).map brownianTwoLineMelonPath = brownianTwoLineDysonPathLaw := by
  let R (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := (normalizedBrownianCenter p,normalizedBrownianDifference p)
  let Q := Prod.map (id : C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)) brownianPitmanGapPath
  have mR : Measurable R := measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference
  have mQ : Measurable Q := measurable_id.prodMap measurable_brownianPitmanGapPath
  change (brownianPathLaw.prod brownianPathLaw).map (centerGapConfigurationPath ∘ Q ∘ R) = _
  rw [← Measure.map_map measurable_centerGapConfigurationPath (mQ.comp mR),← Measure.map_map mQ mR,
    map_normalizedBrownianCenter_difference]
  change ((brownianPathLaw.prod brownianPathLaw).map
    (Prod.map id brownianPitmanGapPath)).map centerGapConfigurationPath = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_brownianPitmanGapPath,Measure.map_id]
  rfl

/-- The Gaussian increment product for the independent melon center. -/
@[expose] def brownianPitmanCenterGridDensity {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (x : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  let τ := Fin.cons (α := fun _ ↦ ℝ≥0) 0 t
  ENNReal.ofReal (∏ i : Fin (n+1), heatKernel (τ i.succ-τ i.castSucc)
    ((firstDifferenceMatrix (n+1)).mulVec x i))

/-- The actual two-line melon on a finite positive time grid has the
Gaussian center product and the BES(3) gap product, in orthogonal
coordinates. -/
theorem map_brownianTwoLineMelonGrid_eq_density {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (ht : StrictMono t) (h0 : 0 < t 0) :
    (brownianPathLaw.prod brownianPathLaw).map (fun p i ↦ brownianTwoLineMelonConfig (t i) p) =
      ((volume.withDensity (brownianPitmanCenterGridDensity t)).prod
        (volume.withDensity (pitmanGridDensity t))).map
          (fun (w : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) i ↦ brownianCenterGapConfig (w.1 i) (w.2 i)) := by
  let τ := Fin.cons (α := fun _ ↦ ℝ≥0) 0 t
  have hτ : StrictMono τ := Fin.strictMono_cons.mpr ⟨fun i ↦ h0.trans_le (ht.monotone (Fin.zero_le i)),ht⟩
  let V (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) := p (t i)
  let W (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) := brownianPitmanGap (t i) p
  let F (w : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) (i : Fin (n+1)) :=
    brownianCenterGapConfig (w.1 i) (w.2 i)
  let R (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := (normalizedBrownianCenter p,normalizedBrownianDifference p)
  have mR : Measurable R := measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference
  have mV : Measurable V := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
  have mW : Measurable W := Measurable.of_eval fun i ↦ measurable_brownianPitmanGap (t i)
  have mF : Measurable F := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    have m₁ : Measurable (fun w : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦ w.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have m₂ : Measurable (fun w : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦ w.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    rw [Fin.forall_fin_two]
    exact ⟨(m₁.sub m₂).div_const _,(m₁.add m₂).div_const _⟩
  have he : (fun p (i : Fin (n+1)) ↦ brownianTwoLineMelonConfig (t i) p) = F ∘ Prod.map V W ∘ R := by
    funext p i
    exact brownianTwoLineMelonConfig_eq_center_gap (t i) p
  rw [he,← Measure.map_map mF ((mV.prodMap mW).comp mR),← Measure.map_map (mV.prodMap mW) mR,
    map_normalizedBrownianCenter_difference,← Measure.map_prod_map _ _ mV mW]
  have hV : brownianPathLaw.map V = volume.withDensity (brownianPitmanCenterGridDensity t) :=
    map_brownianPathLaw_positions τ hτ rfl
  have hW : brownianPathLaw.map W = volume.withDensity (pitmanGridDensity t) :=
    map_brownianPitmanGrid_eq_density t ht h0
  rw [hV,hW]

end HalfSpaceKPZ.Polymer
