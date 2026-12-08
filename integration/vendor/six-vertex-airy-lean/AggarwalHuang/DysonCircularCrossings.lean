import AggarwalHuang.DysonCircularCountResidue

/-!
# The circular contour meets a vertical line on a null parameter set
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem dysonCircularAngle_mem_Icc {r q : ℝ} (hr : 0 < r) (hq : q ∈ Icc (-r) r) :
    dysonCircularAngle r q ∈ Icc 0 Real.pi := by
  constructor
  · exact div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hq.2)) (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
    have h := mul_le_mul_of_nonneg_left hq.1 Real.pi_pos.le
    nlinarith only [h]

theorem strictMonoOn_re_dysonCircularUpperArc {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun q => ((dysonCircularUpperArc r).path q).re) (Icc (-r) r) := by
  intro q hq z hz hqz
  change (circleMap 0 r (dysonCircularAngle r q)).re <
    (circleMap 0 r (dysonCircularAngle r z)).re
  rw [re_circleMap_zero,re_circleMap_zero]
  apply mul_lt_mul_of_pos_left _ hr
  apply Real.strictAntiOn_cos (dysonCircularAngle_mem_Icc hr hz) (dysonCircularAngle_mem_Icc hr hq)
  unfold dysonCircularAngle
  apply div_lt_div_of_pos_right _ (by positivity : 0 < 2*r)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hqz r) Real.pi_pos

theorem ae_verticalLine_ne_dysonCircularUpperArc_re {r : ℝ} (hr : 0 < r) (u : ℝ) :
    ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) r)),
      u ≠ ((dysonCircularUpperArc r).path q).re := by
  let S : Set ℝ := {q | q ∈ Ioc (-r) r ∧ u = ((dysonCircularUpperArc r).path q).re}
  have hSub : S.Subsingleton := by
    intro q hq z hz
    exact (strictMonoOn_re_dysonCircularUpperArc hr).injOn
      (Ioc_subset_Icc_self hq.1) (Ioc_subset_Icc_self hz.1) (hq.2.symm.trans hz.2)
  filter_upwards [ae_restrict_of_ae (hSub.countable.ae_notMem (volume : Measure ℝ)),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := -r) (b := r))] with q hq hIn
  exact fun hEq => hq ⟨hIn,hEq⟩

end

end AggarwalHuang
