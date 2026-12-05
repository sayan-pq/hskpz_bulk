module

public import HalfSpaceKPZ.Polymer.BrownianPitmanPathUpdate
import Mathlib.MeasureTheory.Integral.Prod

/-! # Transport the rank-two hidden maximum through an observation grid -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The density of the hidden maximum given the visible gap. -/
@[expose] def pitmanHiddenUniformDensity (s m : ℝ) : ℝ≥0∞ :=
  (Ioo 0 s).indicator (fun _ ↦ ENNReal.ofReal s⁻¹) m

theorem measurable_pitmanHiddenUniformDensity :
    Measurable (fun w : ℝ × ℝ ↦ pitmanHiddenUniformDensity w.1 w.2) := by
  let D : Set (ℝ × ℝ) := {w | 0 < w.2 ∧ w.2 < w.1}
  have mD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  have he : (fun w : ℝ × ℝ ↦ pitmanHiddenUniformDensity w.1 w.2) =
      D.indicator (fun w ↦ ENNReal.ofReal w.1⁻¹) := by
    funext w
    by_cases h : w ∈ D
    · rw [indicator_of_mem h,pitmanHiddenUniformDensity,indicator_of_mem (show w.2 ∈ Ioo 0 w.1 from h)]
    · rw [indicator_of_notMem h,pitmanHiddenUniformDensity,indicator_of_notMem (show w.2 ∉ Ioo 0 w.1 from h)]
  rw [he]
  exact measurable_fst.inv.ennreal_ofReal.indicator mD

theorem pitmanHiddenUniform_eq_withDensity (r : ℝ) :
    pitmanHiddenUniform r = volume.withDensity (pitmanHiddenUniformDensity r) := by
  change ENNReal.ofReal r⁻¹ • volume.restrict (Ioo 0 r) =
    volume.withDensity ((Ioo 0 r).indicator (fun _ ↦ ENNReal.ofReal r⁻¹))
  rw [withDensity_indicator measurableSet_Ioo,withDensity_const]

theorem lintegral_pitmanHiddenUniformDensity {r : ℝ} (hr : 0 < r) :
    (∫⁻ m, pitmanHiddenUniformDensity r m) = 1 := by
  change (∫⁻ m, (Ioo 0 r).indicator (fun _ ↦ ENNReal.ofReal r⁻¹) m) = 1
  rw [lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo,sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one]

/-- The transition density is supported on positive outgoing gaps. -/
@[expose] def pitmanVisibleTransitionDensity (T : ℝ≥0) (r s : ℝ) : ℝ≥0∞ :=
  (Ioi 0).indicator (fun z ↦ ENNReal.ofReal (besselThreeTransitionDensity T r z)) s

theorem measurable_pitmanVisibleTransitionDensity (T : ℝ≥0) :
    Measurable (fun w : ℝ × ℝ ↦ pitmanVisibleTransitionDensity T w.1 w.2) := by
  let D : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi (0:ℝ)
  have he : (fun w : ℝ × ℝ ↦ pitmanVisibleTransitionDensity T w.1 w.2) =
      D.indicator (fun w ↦ ENNReal.ofReal (besselThreeTransitionDensity T w.1 w.2)) := by
    funext w
    by_cases h : w ∈ D
    · rw [indicator_of_mem h,pitmanVisibleTransitionDensity,indicator_of_mem (show w.2 ∈ Ioi 0 from h)]
    · rw [indicator_of_notMem h,pitmanVisibleTransitionDensity,indicator_of_notMem (show w.2 ∉ Ioi 0 from h)]
  rw [he]
  unfold besselThreeTransitionDensity
  have mArg : Measurable (fun w : ℝ × ℝ ↦ w.2-w.1) := measurable_snd.sub measurable_fst
  have mSum : Measurable (fun w : ℝ × ℝ ↦ w.2+w.1) := measurable_snd.add measurable_fst
  have mE := ((continuous_heatKernel T).measurable.comp mArg).sub
    ((continuous_heatKernel T).measurable.comp mSum)
  exact ((measurable_snd.div measurable_fst).mul mE).ennreal_ofReal.indicator
    (measurableSet_Ioi.preimage measurable_snd)

theorem measurable_pitmanGapMaximumUpdate (T : ℝ≥0) :
    Measurable (fun q : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦ pitmanGapMaximumUpdate T q.1.1 q.1.2 q.2) := by
  unfold pitmanGapMaximumUpdate
  have hR : Measurable (fun q : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦ q.1.1) :=
    measurable_fst.comp measurable_fst
  have hM : Measurable (fun q : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦ q.1.2) :=
    measurable_snd.comp measurable_fst
  have h : Measurable (fun q : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦ 2*q.1.2-q.1.1) :=
    (measurable_const.mul hM).sub hR
  have hm := hM.max (h.add ((measurable_brownianRunningMaximum T).comp measurable_snd))
  exact ((measurable_const.mul hm).sub (h.add ((ContinuousMap.measurable_eval T).comp measurable_snd))).prodMk hm

private theorem pitmanTransition_hidden_factor (T : ℝ≥0) (r s m : ℝ) :
    ENNReal.ofReal (besselThreeTransitionDensity T r s)*pitmanHiddenUniformDensity s m =
      pitmanVisibleTransitionDensity T r s*pitmanHiddenUniformDensity s m := by
  by_cases h : 0 < s
  · rw [pitmanVisibleTransitionDensity,indicator_of_mem h]
  · have hm : m ∉ Ioo 0 s := fun hm ↦ h (hm.1.trans hm.2)
    rw [pitmanHiddenUniformDensity,indicator_of_notMem hm,mul_zero,mul_zero]

theorem map_brownianPitman_updateHidden_uniform_visible {T : ℝ≥0} (hT : 0 < T) {r : ℝ}
    (hr : 0 < r) :
    ((pitmanHiddenUniform r).prod brownianPathLaw).map (fun w ↦ pitmanGapMaximumUpdate T r w.1 w.2) =
      (volume.prod volume).withDensity
        (fun w ↦ pitmanVisibleTransitionDensity T r w.1*pitmanHiddenUniformDensity w.1 w.2) := by
  rw [map_brownianPitman_updateHidden_uniform hT hr]
  congr 1
  funext w
  exact pitmanTransition_hidden_factor T r w.1 w.2

private theorem lintegral_pitman_updateHidden_uniform_visible {T : ℝ≥0} (hT : 0 < T)
    {r : ℝ} (hr : 0 < r) (f : ℝ × ℝ → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ m, ∫⁻ p, f (pitmanGapMaximumUpdate T r m p) ∂brownianPathLaw
      ∂volume.withDensity (pitmanHiddenUniformDensity r)) =
      ∫⁻ w, pitmanVisibleTransitionDensity T r w.1*pitmanHiddenUniformDensity w.1 w.2*f w
        ∂volume.prod volume := by
  let U (w : ℝ × C(ℝ≥0,ℝ)) := pitmanGapMaximumUpdate T r w.1 w.2
  have mJ : Measurable (fun w : ℝ × C(ℝ≥0,ℝ) ↦ ((r,w.1),w.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have mU : Measurable U := (measurable_pitmanGapMaximumUpdate T).comp mJ
  have mFU : Measurable (fun w ↦ f (U w)) := mf.comp mU
  have mV : Measurable (fun w : ℝ × ℝ ↦ pitmanVisibleTransitionDensity T r w.1) :=
    (measurable_pitmanVisibleTransitionDensity T).comp (measurable_const.prodMk measurable_fst)
  have mD : Measurable (fun w : ℝ × ℝ ↦
      pitmanVisibleTransitionDensity T r w.1*pitmanHiddenUniformDensity w.1 w.2) :=
    mV.mul measurable_pitmanHiddenUniformDensity
  change (∫⁻ m, ∫⁻ p, f (U (m,p)) ∂brownianPathLaw ∂volume.withDensity (pitmanHiddenUniformDensity r)) = _
  rw [← pitmanHiddenUniform_eq_withDensity,← lintegral_prod _ mFU.aemeasurable,← lintegral_map mf mU]
  change (∫⁻ w, f w ∂Measure.map (fun w ↦ pitmanGapMaximumUpdate T r w.1 w.2)
    ((pitmanHiddenUniform r).prod brownianPathLaw)) = _
  rw [map_brownianPitman_updateHidden_uniform_visible hT hr,lintegral_withDensity_eq_lintegral_mul _ mD mf]
  rfl

/-- Given a visible history with a density and a conditionally uniform
terminal hidden maximum, a new Brownian increment appends exactly one
Bessel transition factor and restores the terminal uniform law. -/
theorem map_pitmanGrid_density_step {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {T : ℝ≥0} (hT : 0 < T) (r : X → ℝ) (mr : Measurable r)
    (D : X → ℝ≥0∞) (mD : Measurable D) (hD : ∀ x, ¬0 < r x → D x = 0) :
    (((μ.prod volume).withDensity (fun x ↦ D x.1*pitmanHiddenUniformDensity (r x.1) x.2)).prod
      brownianPathLaw).map (fun w ↦ (w.1.1,pitmanGapMaximumUpdate T (r w.1.1) w.1.2 w.2)) =
      (μ.prod (volume.prod volume)).withDensity
        (fun w ↦ D w.1*pitmanVisibleTransitionDensity T (r w.1) w.2.1*pitmanHiddenUniformDensity w.2.1 w.2.2) := by
  let L (z : X × ℝ) := D z.1*pitmanHiddenUniformDensity (r z.1) z.2
  let R (z : X × (ℝ × ℝ)) :=
    D z.1*pitmanVisibleTransitionDensity T (r z.1) z.2.1*pitmanHiddenUniformDensity z.2.1 z.2.2
  let F (w : (X × ℝ) × C(ℝ≥0,ℝ)) := (w.1.1,pitmanGapMaximumUpdate T (r w.1.1) w.1.2 w.2)
  have mL : Measurable L := (mD.comp measurable_fst).mul (measurable_pitmanHiddenUniformDensity.comp
    ((mr.comp measurable_fst).prodMk measurable_snd))
  have mR : Measurable R := ((mD.comp measurable_fst).mul ((measurable_pitmanVisibleTransitionDensity T).comp
    ((mr.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).mul
    (measurable_pitmanHiddenUniformDensity.comp measurable_snd)
  have mF : Measurable F := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_pitmanGapMaximumUpdate T).comp
      ((((mr.comp measurable_fst).prodMk measurable_snd).comp measurable_fst).prodMk measurable_snd))
  change (((μ.prod volume).withDensity L).prod brownianPathLaw).map F = (μ.prod (volume.prod volume)).withDensity R
  apply Measure.ext_of_lintegral
  intro f mf
  have mFU : Measurable (fun w ↦ f (F w)) := mf.comp mF
  let I (z : X × ℝ) := ∫⁻ p, f (F (z,p)) ∂brownianPathLaw
  have mI : Measurable I := mFU.lintegral_prod_right'
  rw [lintegral_map mf mF,lintegral_prod _ mFU.aemeasurable]
  change (∫⁻ z, I z ∂(μ.prod volume).withDensity L) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ mL mI,
    lintegral_withDensity_eq_lintegral_mul _ mR mf,
    lintegral_prod _ (mL.mul mI).aemeasurable,lintegral_prod _ (mR.mul mf).aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ m, D x*pitmanHiddenUniformDensity (r x) m*I (x,m)) =
    ∫⁻ w, D x*pitmanVisibleTransitionDensity T (r x) w.1*pitmanHiddenUniformDensity w.1 w.2*f (x,w)
      ∂volume.prod volume
  by_cases hx : 0 < r x
  · have mJ : Measurable (fun m : ℝ ↦ pitmanHiddenUniformDensity (r x) m*I (x,m)) :=
      (measurable_pitmanHiddenUniformDensity.comp measurable_prodMk_left).mul
        (mI.comp measurable_prodMk_left)
    have mK : Measurable (fun w : ℝ × ℝ ↦
        pitmanVisibleTransitionDensity T (r x) w.1*pitmanHiddenUniformDensity w.1 w.2*f (x,w)) :=
      (((measurable_pitmanVisibleTransitionDensity T).comp (measurable_const.prodMk measurable_fst)).mul
        measurable_pitmanHiddenUniformDensity).mul (mf.comp measurable_prodMk_left)
    -- Use the normalized update on the fiber with prescribed visible history.
    have hFib :
        (∫⁻ m, pitmanHiddenUniformDensity (r x) m*I (x,m)) =
          ∫⁻ w, pitmanVisibleTransitionDensity T (r x) w.1*pitmanHiddenUniformDensity w.1 w.2*f (x,w)
            ∂volume.prod volume := by
      have hU : Measurable (pitmanHiddenUniformDensity (r x)) :=
        measurable_pitmanHiddenUniformDensity.comp measurable_prodMk_left
      have hI : Measurable (fun m : ℝ ↦ I (x,m)) := mI.comp measurable_prodMk_left
      calc
        _ = ∫⁻ m, I (x,m) ∂volume.withDensity (pitmanHiddenUniformDensity (r x)) :=
          (lintegral_withDensity_eq_lintegral_mul _ hU hI).symm
        _ = _ := lintegral_pitman_updateHidden_uniform_visible hT hx (fun w ↦ f (x,w))
          (mf.comp measurable_prodMk_left)
    calc
      _ = D x*(∫⁻ m, pitmanHiddenUniformDensity (r x) m*I (x,m)) := by
        simp_rw [mul_assoc]
        exact lintegral_const_mul _ mJ
      _ = D x*(∫⁻ w, pitmanVisibleTransitionDensity T (r x) w.1*pitmanHiddenUniformDensity w.1 w.2*f (x,w)
          ∂volume.prod volume) := congrArg (D x * ·) hFib
      _ = _ := by
        rw [← lintegral_const_mul _ mK]
        simp_rw [mul_assoc]
  · simp only [hD x hx,zero_mul,lintegral_zero]

end HalfSpaceKPZ.Polymer
