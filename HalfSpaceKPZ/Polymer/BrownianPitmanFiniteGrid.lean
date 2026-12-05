module

public import HalfSpaceKPZ.Polymer.BrownianPitmanGridStep
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit

/-! # The exact BES(3) entrance and transition product on a finite time grid -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- BES(3) entrance density at the first observation, multiplied by the
transition densities of successive observations. -/
@[expose] def pitmanGridDensity {n : ℕ} (t : Fin (n+1) → ℝ≥0) (x : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (besselThreeEntranceDensity (t 0) (x 0)) *
    ∏ i : Fin n, pitmanVisibleTransitionDensity (t i.succ-t i.castSucc) (x i.castSucc) (x i.succ)

theorem measurable_pitmanGridDensity {n : ℕ} (t : Fin (n+1) → ℝ≥0) : Measurable (pitmanGridDensity t) := by
  unfold pitmanGridDensity
  apply Measurable.mul
  · refine Measurable.ennreal_ofReal ?_
    unfold besselThreeEntranceDensity
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0)) ?_ measurable_const
    exact ((measurable_const.mul ((measurable_pi_apply 0).pow_const 2)).div_const _).mul
      ((continuous_heatKernel (t 0)).measurable.comp (measurable_pi_apply 0))
  · apply Finset.measurable_prod
    intro i _
    have h : Measurable (fun x : Fin (n+1) → ℝ ↦ (x i.castSucc,x i.succ)) :=
      (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
    exact (measurable_pitmanVisibleTransitionDensity (t i.succ-t i.castSucc)).comp h

private theorem pitmanGridDensity_snoc {n : ℕ} (t : Fin (n+2) → ℝ≥0) (x : Fin (n+1) → ℝ) (s : ℝ) :
    pitmanGridDensity t (Fin.snoc x s) =
      pitmanGridDensity (t ∘ Fin.castSucc) x *
        pitmanVisibleTransitionDensity (t (Fin.last (n+1))-t (Fin.last n).castSucc) (x (Fin.last n)) s := by
  unfold pitmanGridDensity
  rw [Fin.prod_univ_castSucc,mul_assoc,← Fin.castSucc_zero (n := n+1),Fin.snoc_castSucc]
  simp only [Fin.succ_last,Fin.snoc_castSucc,Fin.snoc_last,← Fin.castSucc_succ,Function.comp_apply]

private theorem pitmanGridDensity_zero_of_last_nonpositive {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (x : Fin (n+1) → ℝ) (hx : ¬0 < x (Fin.last n)) : pitmanGridDensity t x = 0 := by
  cases n with
  | zero =>
      simp only [pitmanGridDensity,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
      have hz : ¬0 < x 0 := hx
      rw [besselThreeEntranceDensity,ite_eq_right hz,ENNReal.ofReal_zero]
  | succ n =>
      rw [pitmanGridDensity,Fin.prod_univ_castSucc,Fin.succ_last,pitmanVisibleTransitionDensity,
        indicator_of_notMem hx,mul_zero,mul_zero]

/-- The visible gaps on a time grid and the hidden maximum at its last observation. -/
@[expose] def pitmanGridState {n : ℕ} (t : Fin (n+1) → ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    (Fin (n+1) → ℝ) × ℝ :=
  (fun i ↦ brownianPitmanGap (t i) p,brownianRunningMaximum (t (Fin.last n)) p)

private theorem measurable_pitmanGridState {n : ℕ} (t : Fin (n+1) → ℝ≥0) : Measurable (pitmanGridState t) :=
  (Measurable.of_eval fun i ↦ measurable_brownianPitmanGap (t i)).prodMk
    (measurable_brownianRunningMaximum _)

private theorem pitmanGridState_stopped {n : ℕ} (t : Fin (n+1) → ℝ≥0) {u : ℝ≥0}
    (ht : ∀ i, t i ≤ u) (p : C(ℝ≥0,ℝ)) :
    pitmanGridState t (stoppedBrownianPath u p) = pitmanGridState t p := by
  have he (v : ℝ≥0) (hv : v ≤ u) : stoppedBrownianPath u p v = p v := by
    change p (min u v) = p v
    rw [min_eq_right hv]
  have hm (v : ℝ≥0) (hv : v ≤ u) :
      brownianRunningMaximum v (stoppedBrownianPath u p) = brownianRunningMaximum v p := by
    apply le_antisymm
    · apply (brownianRunningMaximum_le_iff _ _ _).2
      intro a ha
      rw [he a (ha.trans hv)]
      exact (brownianRunningMaximum_le_iff _ _ _).mp le_rfl a ha
    · apply (brownianRunningMaximum_le_iff _ _ _).2
      intro a ha
      have h := (brownianRunningMaximum_le_iff v (stoppedBrownianPath u p) _).mp le_rfl a ha
      rwa [he a (ha.trans hv)] at h
  apply Prod.ext
  · funext i
    change brownianPitmanGap (t i) (stoppedBrownianPath u p) = brownianPitmanGap (t i) p
    simp only [brownianPitmanGap,hm _ (ht i),he _ (ht i)]
  · exact hm _ (ht _)

private theorem map_pitmanGridState_shifted {n : ℕ} (t : Fin (n+1) → ℝ≥0) {u : ℝ≥0}
    (ht : ∀ i, t i ≤ u) :
    brownianPathLaw.map (fun p ↦ (pitmanGridState t p,shiftedBrownianPath u p)) =
      (brownianPathLaw.map (pitmanGridState t)).prod brownianPathLaw := by
  let H (p : C(ℝ≥0,ℝ)) := (stoppedBrownianPath u p,shiftedBrownianPath u p)
  have mH : Measurable H := (measurable_stoppedBrownianPath u).prodMk (measurable_shiftedBrownianPath u)
  have he : Prod.map (pitmanGridState t) id ∘ H =
      fun p ↦ (pitmanGridState t p,shiftedBrownianPath u p) :=
    funext fun p ↦ Prod.ext (pitmanGridState_stopped t ht p) rfl
  rw [← he,← Measure.map_map ((measurable_pitmanGridState t).prodMap measurable_id) mH,
    map_brownianPath_stopped_shifted_prod u,← Measure.map_prod_map _ _
      (measurable_pitmanGridState t) measurable_id,Measure.map_id,
    Measure.map_map (measurable_pitmanGridState t) (measurable_stoppedBrownianPath u),
    show pitmanGridState t ∘ stoppedBrownianPath u = pitmanGridState t from
      funext (pitmanGridState_stopped t ht)]

private def snocGridEquiv (n : ℕ) : (Fin (n+1) → ℝ) × ℝ ≃ᵐ (Fin (n+2) → ℝ) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) ↦ ℝ) (Fin.last (n+1))).symm

private theorem snocGridEquiv_apply (n : ℕ) (x : (Fin (n+1) → ℝ) × ℝ) :
    snocGridEquiv n x = Fin.snoc (α := fun _ ↦ ℝ) x.1 x.2 := by
  change Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (n+1)) x.2 x.1 = Fin.snoc (α := fun _ ↦ ℝ) x.1 x.2
  rw [Fin.insertNth_last]
  rfl

private theorem measurePreserving_snocGridEquiv (n : ℕ) :
    MeasurePreserving (snocGridEquiv n) (volume.prod volume) volume := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) ↦ ℝ) (Fin.last (n+1))
  have hE : MeasurePreserving E volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove _ _
  exact (hE.symm E).comp Measure.measurePreserving_swap

private def snocPitmanStateEquiv (n : ℕ) :
    (Fin (n+1) → ℝ) × (ℝ × ℝ) ≃ᵐ (Fin (n+2) → ℝ) × ℝ :=
  MeasurableEquiv.prodAssoc.symm.trans ((snocGridEquiv n).prodCongr (MeasurableEquiv.refl ℝ))

private theorem snocPitmanStateEquiv_apply (n : ℕ) (x : (Fin (n+1) → ℝ) × (ℝ × ℝ)) :
    snocPitmanStateEquiv n x = (Fin.snoc x.1 x.2.1,x.2.2) := by
  change (snocGridEquiv n (x.1,x.2.1),x.2.2) = _
  rw [snocGridEquiv_apply]

private theorem measurePreserving_snocPitmanStateEquiv (n : ℕ) :
    MeasurePreserving (snocPitmanStateEquiv n) (volume.prod (volume.prod volume)) (volume.prod volume) := by
  let E : ((Fin (n+1) → ℝ) × ℝ) × ℝ ≃ᵐ (Fin (n+1) → ℝ) × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hE : MeasurePreserving E ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
    ⟨E.measurable,Measure.prodAssoc_prod⟩
  exact ((measurePreserving_snocGridEquiv n).prod (MeasurePreserving.id _)).comp (hE.symm E)

private theorem measurable_pitmanGridStateDensity {n : ℕ} (t : Fin (n+1) → ℝ≥0) :
    Measurable (fun w : (Fin (n+1) → ℝ) × ℝ ↦
      pitmanGridDensity t w.1*pitmanHiddenUniformDensity (w.1 (Fin.last n)) w.2) :=
  by
    have h : Measurable (fun w : (Fin (n+1) → ℝ) × ℝ ↦ (w.1 (Fin.last n),w.2)) :=
      ((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd
    exact ((measurable_pitmanGridDensity t).comp measurable_fst).mul
      (measurable_pitmanHiddenUniformDensity.comp h)

private theorem pitmanGrid_one_state {t : Fin 1 → ℝ≥0} (ht : 0 < t 0) :
    brownianPathLaw.map (pitmanGridState t) =
      (volume.prod volume).withDensity (fun w ↦
        pitmanGridDensity t w.1*pitmanHiddenUniformDensity (w.1 (Fin.last 0)) w.2) := by
  let E : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  let e : ℝ × ℝ ≃ᵐ (Fin 1 → ℝ) × ℝ := E.symm.prodCongr (MeasurableEquiv.refl ℝ)
  have hE : MeasurePreserving E volume volume := measurePreserving_piUnique (fun _ : Fin 1 ↦ volume)
  have he : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (hE.symm E).prod (MeasurePreserving.id _)
  have hFun : pitmanGridState t = e ∘ fun p ↦ (brownianPitmanGap (t 0) p,brownianRunningMaximum (t 0) p) := by
    funext p
    apply Prod.ext
    · funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
    · rfl
  let d (w : (Fin 1 → ℝ) × ℝ) :=
    pitmanGridDensity t w.1*pitmanHiddenUniformDensity (w.1 (Fin.last 0)) w.2
  have hD : (fun w ↦ ENNReal.ofReal (brownianPitmanHiddenEntranceDensity (t 0) w)) = d ∘ e := by
    funext w
    change ENNReal.ofReal (brownianPitmanHiddenEntranceDensity (t 0) w) =
      pitmanGridDensity t (fun _ ↦ w.1)*pitmanHiddenUniformDensity w.1 w.2
    rw [brownianPitmanHiddenEntranceDensity_eq]
    simp only [pitmanGridDensity,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    by_cases hw : w.2 ∈ Ioo 0 w.1
    · rw [indicator_of_mem hw,pitmanHiddenUniformDensity,indicator_of_mem hw,ENNReal.ofReal_mul]
      unfold besselThreeEntranceDensity
      split_ifs
      · exact mul_nonneg (div_nonneg (by positivity) (NNReal.coe_nonneg _)) (heatKernel_nonneg _ _)
      · exact le_rfl
    · rw [indicator_of_notMem hw,pitmanHiddenUniformDensity,indicator_of_notMem hw,mul_zero,mul_zero,
        ENNReal.ofReal_zero]
  rw [hFun,← Measure.map_map e.measurable ((measurable_brownianPitmanGap _).prodMk
    (measurable_brownianRunningMaximum _)),map_brownianPitmanGap_runningMaximum_eq_density ht,hD,
    map_withDensity_eq_of_measurePreserving_equiv e _ _ he (d ∘ e)
      ((measurable_pitmanGridStateDensity t).comp e.measurable)]
  have he' : (d ∘ e) ∘ e.symm = d := funext fun w ↦ congrArg d (e.apply_symm_apply w)
  rw [he']


/-- The pointwise Pitman gap on an ordered positive time grid has the
Bessel entrance and transition product, jointly with the final hidden
maximum whose conditional law is uniform on its visible gap. -/
theorem map_brownianPitmanGridState_eq_density {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (ht : StrictMono t) (h0 : 0 < t 0) :
    brownianPathLaw.map (pitmanGridState t) =
      (volume.prod volume).withDensity (fun w ↦
        pitmanGridDensity t w.1*pitmanHiddenUniformDensity (w.1 (Fin.last n)) w.2) := by
  induction n with
  | zero => exact pitmanGrid_one_state h0
  | succ n ih =>
      let t₀ := t ∘ Fin.castSucc
      let u := t₀ (Fin.last n)
      let v := t (Fin.last (n+1))
      let δ := v-u
      let E := snocPitmanStateEquiv n
      let H (p : C(ℝ≥0,ℝ)) := (pitmanGridState t₀ p,shiftedBrownianPath u p)
      let F (w : ((Fin (n+1) → ℝ) × ℝ) × C(ℝ≥0,ℝ)) :=
        (w.1.1,pitmanGapMaximumUpdate δ (w.1.1 (Fin.last n)) w.1.2 w.2)
      have h₀ : StrictMono t₀ := ht.comp (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)
      have hPos : 0 < t₀ 0 := h0
      have huv : u < v := ht (Fin.castSucc_lt_last _)
      have hδ : 0 < δ := tsub_pos_of_lt huv
      have huδ : u+δ = v := by rw [add_comm,tsub_add_cancel_of_le huv.le]
      have mH : Measurable H := (measurable_pitmanGridState t₀).prodMk (measurable_shiftedBrownianPath u)
      have mQ : Measurable (fun w : ((Fin (n+1) → ℝ) × ℝ) × C(ℝ≥0,ℝ) ↦
          ((w.1.1 (Fin.last n),w.1.2),w.2)) :=
        ((((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd).comp
          measurable_fst).prodMk measurable_snd
      have mF : Measurable F := (measurable_fst.comp measurable_fst).prodMk
        ((measurable_pitmanGapMaximumUpdate δ).comp mQ)
      have hC : pitmanGridState t = E ∘ F ∘ H := by
        funext p
        rw [Function.comp_apply,Function.comp_apply,snocPitmanStateEquiv_apply]
        change pitmanGridState t p =
          (Fin.snoc (pitmanGridState t₀ p).1
            (pitmanGapMaximumUpdate δ (brownianPitmanGap u p) (brownianRunningMaximum u p)
              (shiftedBrownianPath u p)).1,
            (pitmanGapMaximumUpdate δ (brownianPitmanGap u p) (brownianRunningMaximum u p)
              (shiftedBrownianPath u p)).2)
        rw [pitmanGapMaximumUpdate_shifted_eq,huδ]
        apply Prod.ext
        · funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.snoc_last]
            rfl
          · simp only [Fin.snoc_castSucc]
            rfl
        · rfl
      have hH : brownianPathLaw.map H = (brownianPathLaw.map (pitmanGridState t₀)).prod brownianPathLaw :=
        map_pitmanGridState_shifted t₀ (fun i ↦ h₀.monotone (Fin.le_last i))
      rw [hC,← Measure.map_map E.measurable (mF.comp mH),← Measure.map_map mF mH,hH,ih t₀ h₀ hPos]
      change ((((volume.prod volume).withDensity (fun w ↦ pitmanGridDensity t₀ w.1*
          pitmanHiddenUniformDensity (w.1 (Fin.last n)) w.2)).prod brownianPathLaw).map
          (fun w ↦ (w.1.1,pitmanGapMaximumUpdate δ (w.1.1 (Fin.last n)) w.1.2 w.2))).map E = _
      rw [map_pitmanGrid_density_step volume hδ _ (measurable_pi_apply _) _ (measurable_pitmanGridDensity t₀)
        (pitmanGridDensity_zero_of_last_nonpositive t₀)]
      let d (w : (Fin (n+1) → ℝ) × (ℝ × ℝ)) :=
        pitmanGridDensity t₀ w.1*pitmanVisibleTransitionDensity δ (w.1 (Fin.last n)) w.2.1*
          pitmanHiddenUniformDensity w.2.1 w.2.2
      have md : Measurable d :=
        (((measurable_pitmanGridDensity t₀).comp measurable_fst).mul
          ((measurable_pitmanVisibleTransitionDensity δ).comp
            (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd)))).mul
          (measurable_pitmanHiddenUniformDensity.comp measurable_snd)
      change ((volume.prod (volume.prod volume)).withDensity d).map E = _
      rw [map_withDensity_eq_of_measurePreserving_equiv E _ _ (measurePreserving_snocPitmanStateEquiv n) d md]
      congr 1
      have hD (w : (Fin (n+1) → ℝ) × ℝ × ℝ) :
          d w = pitmanGridDensity t (E w).1*pitmanHiddenUniformDensity ((E w).1 (Fin.last (n+1))) (E w).2 := by
        change d w = pitmanGridDensity t (snocPitmanStateEquiv n w).1*
          pitmanHiddenUniformDensity ((snocPitmanStateEquiv n w).1 (Fin.last (n+1))) (snocPitmanStateEquiv n w).2
        rw [snocPitmanStateEquiv_apply,pitmanGridDensity_snoc]
        change d w = pitmanGridDensity t₀ w.1*pitmanVisibleTransitionDensity δ (w.1 (Fin.last n)) w.2.1*
          pitmanHiddenUniformDensity (Fin.snoc (α := fun _ ↦ ℝ) w.1 w.2.1 (Fin.last (n+1))) w.2.2
        rw [Fin.snoc_last]
      funext w
      simpa only [Function.comp_apply,E.apply_symm_apply] using hD (E.symm w)

/-- The visible rank-two gap has the BES(3) entrance and transition density
product on every strictly increasing positive time grid. -/
theorem map_brownianPitmanGrid_eq_density {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (ht : StrictMono t) (h0 : 0 < t 0) :
    brownianPathLaw.map (fun p i ↦ brownianPitmanGap (t i) p) = volume.withDensity (pitmanGridDensity t) := by
  change brownianPathLaw.map (Prod.fst ∘ pitmanGridState t) = _
  rw [← Measure.map_map measurable_fst (measurable_pitmanGridState t),map_brownianPitmanGridState_eq_density t ht h0]
  apply Measure.ext_of_lintegral
  intro f mf
  have mF : Measurable (fun w : (Fin (n+1) → ℝ) × ℝ ↦ f w.1) := mf.comp measurable_fst
  have mD := measurable_pitmanGridStateDensity t
  rw [lintegral_map mf measurable_fst,lintegral_withDensity_eq_lintegral_mul _ mD mF,
    lintegral_prod _ (mD.mul mF).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_pitmanGridDensity t) mf]
  apply lintegral_congr
  intro x
  change (∫⁻ m, pitmanGridDensity t x*pitmanHiddenUniformDensity (x (Fin.last n)) m*f x) =
    pitmanGridDensity t x*f x
  by_cases hx : 0 < x (Fin.last n)
  · have mU : Measurable (pitmanHiddenUniformDensity (x (Fin.last n))) :=
      measurable_pitmanHiddenUniformDensity.comp measurable_prodMk_left
    simp_rw [mul_assoc]
    rw [lintegral_const_mul _ (mU.mul_const _)]
    have h : (∫⁻ m, pitmanHiddenUniformDensity (x (Fin.last n)) m*f x) = f x := by
      rw [lintegral_mul_const _ mU,lintegral_pitmanHiddenUniformDensity hx,one_mul]
    rw [h]
  · simp only [pitmanGridDensity_zero_of_last_nonpositive t x hx,zero_mul,lintegral_zero]

end HalfSpaceKPZ.Polymer
