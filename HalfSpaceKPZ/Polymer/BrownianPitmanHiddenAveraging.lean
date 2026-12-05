module

public import HalfSpaceKPZ.Polymer.BrownianPitmanUpdate
public import HalfSpaceKPZ.Polymer.BrownianPitmanIntertwining
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Averaging the rank-two Pitman hidden maximum -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem kernelDifference_nonnegative (T : ℝ≥0) {r s m : ℝ} (hmr : m ≤ r) (hms : m ≤ s) :
    0 ≤ heatKernel T (s-r)-heatKernel T (s+r-2*m) := by
  apply sub_nonneg.mpr
  rw [heatKernel_apply,heatKernel_apply]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hmr) (sub_nonneg.mpr hms)]

/-- The joint density after averaging the old and new maximum contributions
over Lebesgue measure on the interval from zero to the current gap.
Dividing by the current gap normalizes the uniform hidden maximum. -/
theorem pitman_updateHidden_density {T : ℝ≥0} {r : ℝ} (hr : 0 < r) (s m' : ℝ) :
    (Ioo 0 r).indicator (fun m ↦ ENNReal.ofReal (pitmanOldMaximumGapDensity T r m s)) m' +
      (∫⁻ m in Ioo 0 r, ENNReal.ofReal (pitmanNewMaximumGapDensity T r m (s,m'))) =
      (Ioo 0 s).indicator (fun _ ↦ ENNReal.ofReal (heatKernel T (s-r)-heatKernel T (s+r))) m' := by
  let f (m : ℝ) := 2*(s+r-2*m)/(T:ℝ)*heatKernel T (s+r-2*m)
  by_cases hs : m' ∈ Ioo 0 s
  · rw [indicator_of_mem hs]
    have hF : (fun m ↦ ENNReal.ofReal (pitmanNewMaximumGapDensity T r m (s,m'))) =
        (Iio m').indicator (fun m ↦ ENNReal.ofReal (f m)) := by
      funext m
      by_cases hm : m < m'
      · rw [indicator_of_mem hm,pitmanNewMaximumGapDensity,ite_eq_left (show m < m' ∧ m' < s from ⟨hm,hs.2⟩)]
      · rw [indicator_of_notMem hm,pitmanNewMaximumGapDensity,ite_eq_right (fun h ↦ hm h.1),
          ENNReal.ofReal_zero]
    have hSets : Iio m' ∩ Ioo 0 r = Ioo 0 (min r m') := by
      ext m
      simp only [mem_inter_iff,mem_Ioo,mem_Iio,lt_min_iff]
      tauto
    rw [hF,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,hSets]
    have hOld : (Ioo 0 r).indicator (fun m ↦ ENNReal.ofReal (pitmanOldMaximumGapDensity T r m s)) m' =
        ENNReal.ofReal (if m' ≤ r then heatKernel T (s-r)-heatKernel T (s+r-2*m') else 0) := by
      rcases lt_trichotomy m' r with h | h | h
      · rw [indicator_of_mem (show m' ∈ Ioo 0 r from ⟨hs.1,h⟩),pitmanOldMaximumGapDensity,
          ite_eq_left hs.2,ite_eq_left h.le]
      · rw [indicator_of_notMem (show ¬m' ∈ Ioo 0 r from fun hs ↦ h.not_lt hs.2),
          ite_eq_left h.le,h,show s+r-2*r = s-r by ring,sub_self,ENNReal.ofReal_zero]
      · rw [indicator_of_notMem (show ¬m' ∈ Ioo 0 r from fun hs ↦ h.not_gt hs.2),
          ite_eq_right h.not_ge,ENNReal.ofReal_zero]
    have hC : Continuous f := by
      have h : Continuous (fun m : ℝ ↦ s+r-2*m) := continuous_const.sub (continuous_id.const_mul 2)
      exact ((h.const_mul 2).div_const _).mul ((continuous_heatKernel T).comp h)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (min r m'))] f := by
      apply (ae_restrict_iff' measurableSet_Ioc).2
      exact ae_of_all _ fun m hm ↦ by
        have hm₁ := hm.2.trans (min_le_left _ _)
        have hm₂ := hm.2.trans (min_le_right _ _)
        have hz : 0 ≤ s+r-2*m := by linarith only [hs.2,hm₁,hm₂]
        exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hz)
          (NNReal.coe_nonneg _)) (heatKernel_nonneg _ _)
    have hInt := hC.intervalIntegrable (μ := volume) 0 (min r m')
    have hOldNN : 0 ≤ (if m' ≤ r then heatKernel T (s-r)-heatKernel T (s+r-2*m') else 0) := by
      split_ifs with h
      · exact kernelDifference_nonnegative T h hs.2.le
      · exact le_rfl
    have hNewNN : 0 ≤ ∫ m in 0..min r m', f m := by
      rw [intervalIntegral.integral_of_le (le_min hr.le hs.1.le)]
      exact integral_nonneg_of_ae hnn
    rw [hOld,restrict_Ioo_eq_restrict_Ioc,← ofReal_integral_eq_lintegral_ofReal hInt.1 hnn,
      ← intervalIntegral.integral_of_le (le_min hr.le hs.1.le),
      ← ENNReal.ofReal_add hOldNN hNewNN]
    exact congrArg ENNReal.ofReal (pitman_hiddenMaximum_intertwining T r s m')
  · rw [indicator_of_notMem hs]
    have hd (m : ℝ) (hm : m ∈ Ioo 0 r) : pitmanNewMaximumGapDensity T r m (s,m') = 0 := by
      rw [pitmanNewMaximumGapDensity,ite_eq_right]
      exact fun h ↦ hs ⟨hm.1.trans h.1,h.2⟩
    have hNew : (∫⁻ m in Ioo 0 r, ENNReal.ofReal (pitmanNewMaximumGapDensity T r m (s,m'))) = 0 := by
      have he : (fun m ↦ ENNReal.ofReal (pitmanNewMaximumGapDensity T r m (s,m'))) =ᵐ[volume.restrict (Ioo 0 r)] fun _ ↦ 0 := by
        apply (ae_restrict_iff' measurableSet_Ioo).2
        exact ae_of_all _ fun m hm ↦ by
          change ENNReal.ofReal (pitmanNewMaximumGapDensity T r m (s,m')) = 0
          rw [hd m hm,ENNReal.ofReal_zero]
      rw [lintegral_congr_ae he,lintegral_zero]
    rw [hNew,add_zero]
    by_cases hm : m' ∈ Ioo 0 r
    · rw [indicator_of_mem hm,pitmanOldMaximumGapDensity,ite_eq_right (fun h ↦ hs ⟨hm.1,h⟩),
        ENNReal.ofReal_zero]
    · exact indicator_of_notMem hm _

/-- Averaging over the incoming hidden maximum gives a density constant in the
outgoing hidden maximum on the interval from zero to the outgoing gap. -/
theorem lintegral_brownianPitman_updateHidden {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : 0 < r)
    (f : ℝ × ℝ → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ m in Ioo 0 r, ∫⁻ p, f (pitmanGapMaximumUpdate T r m p) ∂brownianPathLaw) =
      ∫⁻ w, (Ioo 0 w.1).indicator (fun _ ↦ ENNReal.ofReal (heatKernel T (w.1-r)-heatKernel T (w.1+r))) w.2 *
        f w ∂volume.prod volume := by
  let L := Ioo (0:ℝ) r
  let ρ := (volume : Measure ℝ).restrict L
  let D (w : ℝ × ℝ) := ENNReal.ofReal (pitmanOldMaximumGapDensity T r w.2 w.1)
  let E (w : (ℝ × ℝ) × ℝ) := ENNReal.ofReal (pitmanNewMaximumGapDensity T r w.2 w.1)
  have mD : Measurable D := by
    unfold D pitmanOldMaximumGapDensity
    refine (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const).ennreal_ofReal
    exact ((continuous_heatKernel T).measurable.comp (measurable_fst.sub_const _)).sub
      ((continuous_heatKernel T).measurable.comp ((measurable_fst.add_const _).sub
        (measurable_const.mul measurable_snd)))
  have mE : Measurable E := by
    unfold E pitmanNewMaximumGapDensity
    have m₁ : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ w.1.1) := measurable_fst.comp measurable_fst
    have m₂ : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ w.1.2) := measurable_snd.comp measurable_fst
    have m₃ : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ 2*w.2) := measurable_const.mul measurable_snd
    have mA := (m₁.add_const r).sub m₃
    refine (Measurable.ite ((measurableSet_lt measurable_snd m₂).inter (measurableSet_lt m₂ m₁))
      ?_ measurable_const).ennreal_ofReal
    exact ((measurable_const.mul mA).div_const _).mul ((continuous_heatKernel T).measurable.comp mA)
  let g (w : ℝ × ℝ) := L.indicator (fun m ↦ D (w.1,m)) w.2 * f w
  let v (w : (ℝ × ℝ) × ℝ) := E w * f w.1
  have mg : Measurable g := by
    have hm : MeasurableSet (Prod.snd ⁻¹' L : Set (ℝ × ℝ)) := measurableSet_Ioo.preimage measurable_snd
    have h : (fun w : ℝ × ℝ ↦ L.indicator (fun m ↦ D (w.1,m)) w.2) = (Prod.snd ⁻¹' L).indicator D := by
      funext w
      by_cases hw : w.2 ∈ L
      · simp only [indicator_of_mem hw,indicator_of_mem (show w ∈ Prod.snd ⁻¹' L from hw)]
      · simp only [indicator_of_notMem hw,indicator_of_notMem (show w ∉ Prod.snd ⁻¹' L from hw)]
    convert (mD.indicator hm).mul mf using 1
    funext w
    exact congrArg (· * f w) (congrFun h w)
  have mv : Measurable v := mE.mul (mf.comp measurable_fst)
  have hSplit :
      (∫⁻ m, ∫⁻ p, f (pitmanGapMaximumUpdate T r m p) ∂brownianPathLaw ∂ρ) =
        (∫⁻ m, (∫⁻ s, D (s,m)*f (s,m)) + ∫⁻ w, v (w,m) ∂volume.prod volume ∂ρ) := by
    apply lintegral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioo).2
    exact ae_of_all _ fun m hm ↦ lintegral_brownianPitman_update hT hm.2 f mf
  have hOld : (∫⁻ m, ∫⁻ s, D (s,m)*f (s,m) ∂volume ∂ρ) = ∫⁻ w, g w ∂volume.prod volume := by
    rw [lintegral_prod_symm' g mg,← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro m
    by_cases hm : m ∈ L
    · rw [indicator_of_mem hm]
      exact lintegral_congr fun s ↦ by simp only [g,indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      simp only [g,indicator_of_notMem hm,zero_mul,lintegral_zero]
  have hNew : (∫⁻ m, ∫⁻ w, v (w,m) ∂volume.prod volume ∂ρ) =
      ∫⁻ w, (∫⁻ m, E (w,m) ∂ρ)*f w ∂volume.prod volume := by
    rw [← lintegral_prod_symm' v mv,lintegral_prod v mv.aemeasurable]
    apply lintegral_congr
    intro w
    have h : Measurable (fun m : ℝ ↦ E (w,m)) := mE.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ m, E (w,m)*f w ∂ρ) = _
    exact lintegral_mul_const _ h
  have mOld : Measurable (fun m : ℝ ↦ ∫⁻ s, D (s,m)*f (s,m)) := by
    have h : Measurable (fun w : ℝ × ℝ ↦ D w.swap*f w.swap) := (mD.mul mf).comp measurable_swap
    exact h.lintegral_prod_right
  change (∫⁻ m, ∫⁻ p, f (pitmanGapMaximumUpdate T r m p) ∂brownianPathLaw ∂ρ) = _
  rw [hSplit,lintegral_add_left mOld,hOld,hNew,← lintegral_add_left mg]
  apply lintegral_congr
  intro w
  rw [show g w = L.indicator (fun m ↦ D (w.1,m)) w.2*f w by rfl,← add_mul]
  exact congrArg (· * f w) (pitman_updateHidden_density (T := T) hr w.1 w.2)

/-- Lebesgue probability measure on the positive hidden-maximum interval. -/
@[expose] def pitmanHiddenUniform (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal r⁻¹ • volume.restrict (Ioo 0 r)

/-- The one-step density factors into the Bessel transition times the
conditional uniform density of the new hidden maximum. -/
theorem pitman_updateHiddenDensity_factor (T : ℝ≥0) {r : ℝ} (hr : 0 < r) (s m : ℝ) :
    ENNReal.ofReal r⁻¹ *
      (Ioo 0 s).indicator (fun _ ↦ ENNReal.ofReal (heatKernel T (s-r)-heatKernel T (s+r))) m =
      ENNReal.ofReal (besselThreeTransitionDensity T r s) *
        (Ioo 0 s).indicator (fun _ ↦ ENNReal.ofReal s⁻¹) m := by
  by_cases hm : m ∈ Ioo 0 s
  · have hs : 0 < s := hm.1.trans hm.2
    have hB : 0 ≤ besselThreeTransitionDensity T r s := by
      unfold besselThreeTransitionDensity
      refine mul_nonneg (div_nonneg hs.le hr.le) ?_
      simpa only [mul_zero,sub_zero] using kernelDifference_nonnegative T (m := 0) hr.le hs.le
    simp only [indicator_of_mem hm]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),← ENNReal.ofReal_mul hB]
    congr 1
    unfold besselThreeTransitionDensity
    field_simp
  · simp only [indicator_of_notMem hm,mul_zero]

/-- The Pitman visible gap moves by the BES(3) kernel, and the updated hidden
maximum is again uniform given the outgoing visible gap. -/
theorem map_brownianPitman_updateHidden_uniform {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    ((pitmanHiddenUniform r).prod brownianPathLaw).map (fun w ↦ pitmanGapMaximumUpdate T r w.1 w.2) =
      (volume.prod volume).withDensity (fun w ↦ ENNReal.ofReal (besselThreeTransitionDensity T r w.1) *
        (Ioo 0 w.1).indicator (fun _ ↦ ENNReal.ofReal w.1⁻¹) w.2) := by
  let U (w : ℝ × C(ℝ≥0,ℝ)) := pitmanGapMaximumUpdate T r w.1 w.2
  let d (w : ℝ × ℝ) :=
    (Ioo 0 w.1).indicator (fun _ ↦ ENNReal.ofReal (heatKernel T (w.1-r)-heatKernel T (w.1+r))) w.2
  let e (w : ℝ × ℝ) := ENNReal.ofReal (besselThreeTransitionDensity T r w.1) *
    (Ioo 0 w.1).indicator (fun _ ↦ ENNReal.ofReal w.1⁻¹) w.2
  have mU : Measurable U := by
    unfold U pitmanGapMaximumUpdate
    have h : Measurable (fun w : ℝ × C(ℝ≥0,ℝ) ↦ 2*w.1-r) :=
      (measurable_const.mul measurable_fst).sub_const _
    have mM := measurable_fst.max (h.add ((measurable_brownianRunningMaximum T).comp measurable_snd))
    exact ((measurable_const.mul mM).sub (h.add ((ContinuousMap.measurable_eval T).comp measurable_snd))).prodMk mM
  have md : Measurable d := by
    have hSet : MeasurableSet {w : ℝ × ℝ | 0 < w.2 ∧ w.2 < w.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
    have h : d = ({w : ℝ × ℝ | 0 < w.2 ∧ w.2 < w.1} : Set (ℝ × ℝ)).indicator
        (fun w ↦ ENNReal.ofReal (heatKernel T (w.1-r)-heatKernel T (w.1+r))) := by
      funext w
      by_cases h : w.2 ∈ Ioo 0 w.1
      · rw [indicator_of_mem (show 0 < w.2 ∧ w.2 < w.1 from h)]
        exact indicator_of_mem h _
      · rw [indicator_of_notMem (show ¬(0 < w.2 ∧ w.2 < w.1) from h)]
        exact indicator_of_notMem h _
    rw [h]
    exact (((continuous_heatKernel T).measurable.comp (measurable_fst.sub_const _)).sub
      ((continuous_heatKernel T).measurable.comp (measurable_fst.add_const _))).ennreal_ofReal.indicator hSet
  have hD : (fun w ↦ ENNReal.ofReal r⁻¹*d w) = e :=
    funext fun w ↦ pitman_updateHiddenDensity_factor T hr w.1 w.2
  have me : Measurable e := by
    rw [← hD]
    exact measurable_const.mul md
  change ((pitmanHiddenUniform r).prod brownianPathLaw).map U = (volume.prod volume).withDensity e
  apply Measure.ext_of_lintegral
  intro f mf
  have mFU : Measurable (fun w ↦ f (U w)) := mf.comp mU
  rw [lintegral_map mf mU,pitmanHiddenUniform,Measure.prod_smul_left,lintegral_smul_measure,
    lintegral_prod _ mFU.aemeasurable,lintegral_withDensity_eq_lintegral_mul _ me mf]
  change ENNReal.ofReal r⁻¹ *
    (∫⁻ m in Ioo 0 r, ∫⁻ p, f (pitmanGapMaximumUpdate T r m p) ∂brownianPathLaw) = _
  rw [lintegral_brownianPitman_updateHidden hT hr f mf]
  change ENNReal.ofReal r⁻¹ * (∫⁻ w, d w*f w ∂volume.prod volume) = _
  have mdf : Measurable (fun w ↦ d w*f w) := md.mul mf
  rw [← lintegral_const_mul _ mdf]
  exact lintegral_congr fun w ↦ by
    change ENNReal.ofReal r⁻¹*(d w*f w) = e w*f w
    rw [← mul_assoc,congrFun hD w]

end HalfSpaceKPZ.Polymer
