module

public import HalfSpaceKPZ.Polymer.BrownianEndpointMaximum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod

/-! # Brownian updates of the rank-two Pitman gap

For a current gap and maximum, the next maximum either stays at its
current value or is attained by the new Brownian increment. The first
part has a density only in the gap. The second has a joint density.
-/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The reflected Gaussian density for an update without a new maximum. -/
@[expose] def pitmanOldMaximumGapDensity (T : ℝ≥0) (r m s : ℝ) : ℝ :=
  if m < s then heatKernel T (s-r)-heatKernel T (s+r-2*m) else 0

/-- The joint density for an update attaining a new maximum. -/
@[expose] def pitmanNewMaximumGapDensity (T : ℝ≥0) (r m : ℝ) (w : ℝ × ℝ) : ℝ :=
  if m < w.2 ∧ w.2 < w.1 then 2*(w.1+r-2*m)/(T:ℝ)*heatKernel T (w.1+r-2*m) else 0

/-- The gap law restricted to the event that the old maximum stays fixed. -/
theorem map_brownianPitman_update_oldMaximum {T : ℝ≥0} (hT : 0 < T) {r m : ℝ} (hmr : m < r) :
    (brownianPathLaw.restrict {p | brownianRunningMaximum T p ≤ r-m}).map (fun p ↦ r-p T) =
      volume.withDensity (fun s ↦ ENNReal.ofReal (pitmanOldMaximumGapDensity T r m s)) := by
  let G (p : C(ℝ≥0,ℝ)) := r-p T
  let H (b : ℝ) := r-b
  let D := {p | brownianRunningMaximum T p ≤ r-m}
  let d (s : ℝ) := ENNReal.ofReal (pitmanOldMaximumGapDensity T r m s)
  have mH : Measurable H := measurable_const.sub measurable_id
  have mG : Measurable G := mH.comp (ContinuousMap.measurable_eval T)
  have md : Measurable d := by
    unfold d pitmanOldMaximumGapDensity
    refine (Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const).ennreal_ofReal
    exact ((continuous_heatKernel T).measurable.comp (measurable_id.sub_const _)).sub
      ((continuous_heatKernel T).measurable.comp ((measurable_id.add_const _).sub_const _))
  change (brownianPathLaw.restrict D).map G = volume.withDensity d
  ext V mV
  rw [Measure.map_apply mG mV,Measure.restrict_apply (mV.preimage mG),withDensity_apply _ mV]
  have hE : G ⁻¹' V ∩ D = {p | p T ∈ H ⁻¹' V ∧ brownianRunningMaximum T p ≤ r-m} := rfl
  rw [hE,measure_brownianEndpoint_runningMaximum_le hT (mV.preimage mH)]
  have hd (b : ℝ) : (if max 0 b < r-m then
      ENNReal.ofReal (heatKernel T b-heatKernel T (2*(r-m)-b)) else 0) = d (H b) := by
    have he : max 0 b < r-m ↔ m < H b := by
      rw [max_lt_iff]
      have hrm : 0 < r-m := sub_pos.mpr hmr
      simp only [hrm,true_and,H]
      constructor <;> intro h <;> linarith
    have h₁ : heatKernel T (H b-r) = heatKernel T b := by
      rw [show H b-r = -b by dsimp [H]; ring,heatKernel_neg]
    have h₂ : H b+r-2*m = 2*(r-m)-b := by dsimp [H]; ring
    simp only [d,pitmanOldMaximumGapDensity]
    by_cases hb : max 0 b < r-m
    · rw [ite_eq_left hb,ite_eq_left (he.mp hb),h₁,h₂]
    · rw [ite_eq_right hb,ite_eq_right (hb ∘ he.mpr),ENNReal.ofReal_zero]
  simp_rw [hd]
  rw [← lintegral_indicator (mV.preimage mH),← lintegral_indicator mV]
  have hInd : (H ⁻¹' V).indicator (fun b ↦ d (H b)) = V.indicator d ∘ H :=
    funext fun x ↦ indicator_comp_right (s := V) (g := d) (x := x) H
  rw [hInd]
  exact (Measure.measurePreserving_sub_left volume r).lintegral_comp (md.indicator mV)

private theorem measurePreserving_shift_both (b : ℝ) :
    MeasurePreserving (fun w : ℝ × ℝ ↦ (w.1+b,w.2+b)) (volume.prod volume) (volume.prod volume) := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) b).comp
    (Measure.measurePreserving_sub_left volume 0)
  have hp : MeasurePreserving (fun x : ℝ ↦ x+b) volume volume := by
    convert h using 1
    funext x
    simp [Function.comp_apply,add_comm]
  exact hp.prod hp

private theorem measurable_brownianPitmanHiddenEntranceDensity_aux (T : ℝ≥0) :
    Measurable (brownianPitmanHiddenEntranceDensity T) := by
  unfold brownianPitmanHiddenEntranceDensity
  refine Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)) ?_ measurable_const
  exact ((measurable_const.mul measurable_fst).div_const _).mul
    ((continuous_heatKernel T).measurable.comp measurable_fst)

/-- The contribution from Brownian paths that increase the hidden maximum. -/
theorem lintegral_brownianPitman_update_newMaximum {T : ℝ≥0} (hT : 0 < T) {r m : ℝ} (hmr : m < r)
    (f : ℝ × ℝ → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ p in {p | r-m < brownianRunningMaximum T p},
      f (brownianPitmanGap T p+2*m-r,brownianRunningMaximum T p+2*m-r) ∂brownianPathLaw) =
      ∫⁻ w, ENNReal.ofReal (pitmanNewMaximumGapDensity T r m w)*f w ∂volume.prod volume := by
  let b := 2*m-r
  let F (p : C(ℝ≥0,ℝ)) := (brownianPitmanGap T p,brownianRunningMaximum T p)
  let S (w : ℝ × ℝ) := (w.1+b,w.2+b)
  let A : Set (ℝ × ℝ) := {w | r-m < w.2}
  let d (w) := ENNReal.ofReal (brownianPitmanHiddenEntranceDensity T w)
  have mF : Measurable F := (measurable_brownianPitmanGap T).prodMk (measurable_brownianRunningMaximum T)
  have mS : Measurable S := (measurePreserving_shift_both b).measurable
  have mA : MeasurableSet A := measurableSet_lt measurable_const measurable_snd
  have md : Measurable d := (measurable_brownianPitmanHiddenEntranceDensity_aux T).ennreal_ofReal
  have hMeas : Measurable (A.indicator (f ∘ S)) := (mf.comp mS).indicator mA
  have hEq (w : ℝ × ℝ) :
      d w * A.indicator (f ∘ S) w =
        ENNReal.ofReal (pitmanNewMaximumGapDensity T r m (S w))*f (S w) := by
    have he : m < (S w).2 ↔ w ∈ A := by
      change m < w.2 + (2*m-r) ↔ r-m < w.2
      constructor <;> intro h <;> linarith
    by_cases hw : w ∈ A
    · have hw₀ : 0 < w.2 := (sub_pos.mpr hmr).trans hw
      by_cases h' : w.2 < w.1
      · have hh : (S w).2 < (S w).1 := by
          change w.2+b < w.1+b
          linarith only [h']
        rw [indicator_of_mem hw,Function.comp_apply,pitmanNewMaximumGapDensity,ite_eq_left ⟨he.mpr hw,hh⟩]
        have hi : w.2 ∈ Ioo 0 w.1 := ⟨hw₀,h'⟩
        simp only [d,brownianPitmanHiddenEntranceDensity,ite_eq_left hi]
        rw [show (S w).1+r-2*m = w.1 by dsimp [S,b]; ring]
      · have hh : ¬(S w).2 < (S w).1 := by
          simpa only [S,add_lt_add_iff_right] using h'
        rw [pitmanNewMaximumGapDensity,ite_eq_right (fun h ↦ hh h.2)]
        have hi : ¬w.2 ∈ Ioo 0 w.1 := fun h ↦ h' h.2
        simp only [d,brownianPitmanHiddenEntranceDensity,ite_eq_right hi,ENNReal.ofReal_zero,zero_mul]
    · rw [indicator_of_notMem hw,pitmanNewMaximumGapDensity,ite_eq_right (fun h ↦ hw (he.mp h.1))]
      simp only [ENNReal.ofReal_zero,zero_mul,mul_zero]
  have mNew : Measurable (fun w : ℝ × ℝ ↦ ENNReal.ofReal (pitmanNewMaximumGapDensity T r m w)*f w) := by
    apply Measurable.mul _ mf
    unfold pitmanNewMaximumGapDensity
    refine (Measurable.ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)) ?_ measurable_const).ennreal_ofReal
    have h : Measurable (fun w : ℝ × ℝ ↦ w.1+r-2*m) :=
      (measurable_fst.add_const r).sub_const (2*m)
    exact ((measurable_const.mul h).div_const _).mul ((continuous_heatKernel T).measurable.comp h)
  have he (p : C(ℝ≥0,ℝ)) :
      (S (F p)) = (brownianPitmanGap T p+2*m-r,brownianRunningMaximum T p+2*m-r) := by
    apply Prod.ext <;> dsimp [S,F,b] <;> ring
  simp_rw [← he]
  change (∫⁻ p in F ⁻¹' A, (f ∘ S ∘ F) p ∂brownianPathLaw) = _
  rw [← lintegral_indicator (mA.preimage mF)]
  have hInd : (F ⁻¹' A).indicator (f ∘ S ∘ F) = A.indicator (f ∘ S) ∘ F :=
    funext fun p ↦ indicator_comp_right (s := A) (g := f ∘ S) (x := p) F
  rw [hInd,lintegral_comp hMeas mF]
  change (∫⁻ w, A.indicator (f ∘ S) w ∂
      brownianPathLaw.map (fun p ↦ (brownianPitmanGap T p,brownianRunningMaximum T p))) = _
  rw [map_brownianPitmanGap_runningMaximum_eq_density hT,
    lintegral_withDensity_eq_lintegral_mul _ md hMeas]
  rw [← (measurePreserving_shift_both b).lintegral_comp mNew]
  exact lintegral_congr hEq

/-- Apply a Brownian increment path to the current gap and maximum. -/
@[expose] def pitmanGapMaximumUpdate (T : ℝ≥0) (r m : ℝ) (p : C(ℝ≥0,ℝ)) : ℝ × ℝ :=
  let m' := max m (2*m-r+brownianRunningMaximum T p)
  (2*m'-(2*m-r+p T),m')

/-- Decomposition into the fixed and increasing maximum cases, for all
nonnegative measurable tests of the next gap and maximum. -/
theorem lintegral_brownianPitman_update {T : ℝ≥0} (hT : 0 < T) {r m : ℝ} (hmr : m < r)
    (f : ℝ × ℝ → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ p, f (pitmanGapMaximumUpdate T r m p) ∂brownianPathLaw) =
      (∫⁻ s, ENNReal.ofReal (pitmanOldMaximumGapDensity T r m s)*f (s,m)) +
      ∫⁻ w, ENNReal.ofReal (pitmanNewMaximumGapDensity T r m w)*f w ∂volume.prod volume := by
  let D := {p | brownianRunningMaximum T p ≤ r-m}
  have mD : MeasurableSet D := measurableSet_le (measurable_brownianRunningMaximum T) measurable_const
  rw [← lintegral_add_compl _ mD]
  congr 1
  · have he (p : C(ℝ≥0,ℝ)) (hp : p ∈ D) : pitmanGapMaximumUpdate T r m p = (r-p T,m) := by
      have h : 2*m-r+brownianRunningMaximum T p ≤ m := by
        change brownianRunningMaximum T p ≤ r-m at hp
        linarith only [hp]
      simp only [pitmanGapMaximumUpdate,max_eq_left h,Prod.mk.injEq,and_true]
      ring
    calc
      _ = ∫⁻ p in D, f (r-p T,m) ∂brownianPathLaw := by
        apply lintegral_congr_ae
        exact (ae_restrict_iff' mD).2 (ae_of_all _ fun p hp ↦ congrArg f (he p hp))
      _ = _ := by
        have hM : Measurable (fun p : C(ℝ≥0,ℝ) ↦ r-p T) :=
          measurable_const.sub (ContinuousMap.measurable_eval T)
        have hF : Measurable (fun s : ℝ ↦ f (s,m)) := mf.comp (measurable_id.prodMk measurable_const)
        rw [← lintegral_map hF hM,map_brownianPitman_update_oldMaximum hT hmr]
        have hd : Measurable (fun s ↦ ENNReal.ofReal (pitmanOldMaximumGapDensity T r m s)) := by
          unfold pitmanOldMaximumGapDensity
          refine (Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const).ennreal_ofReal
          exact ((continuous_heatKernel T).measurable.comp (measurable_id.sub_const _)).sub
            ((continuous_heatKernel T).measurable.comp ((measurable_id.add_const _).sub_const _))
        rw [lintegral_withDensity_eq_lintegral_mul _ hd hF]
        rfl
  · have he (p : C(ℝ≥0,ℝ)) (hp : p ∈ Dᶜ) :
        pitmanGapMaximumUpdate T r m p =
          (brownianPitmanGap T p+2*m-r,brownianRunningMaximum T p+2*m-r) := by
      change ¬brownianRunningMaximum T p ≤ r-m at hp
      have h : m ≤ 2*m-r+brownianRunningMaximum T p := by linarith only [lt_of_not_ge hp]
      simp only [pitmanGapMaximumUpdate,max_eq_right h,brownianPitmanGap,Prod.mk.injEq]
      constructor <;> ring
    calc
      _ = ∫⁻ p in Dᶜ, f (brownianPitmanGap T p+2*m-r,brownianRunningMaximum T p+2*m-r) ∂brownianPathLaw := by
        apply lintegral_congr_ae
        exact (ae_restrict_iff' mD.compl).2 (ae_of_all _ fun p hp ↦ congrArg f (he p hp))
      _ = _ := by
        have hc : Dᶜ = {p | r-m < brownianRunningMaximum T p} := by
          ext p
          change (¬brownianRunningMaximum T p ≤ r-m) ↔ r-m < brownianRunningMaximum T p
          exact not_le
        rw [hc,lintegral_brownianPitman_update_newMaximum hT hmr f mf]

end HalfSpaceKPZ.Polymer
