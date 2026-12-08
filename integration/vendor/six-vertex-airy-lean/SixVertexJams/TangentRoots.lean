import SixVertexJams.ArcticGraph

/-!
# The two tangent parameters in the large-deviation region

At fixed height the tangent coordinate decreases to the arctic graph,
then increases to one. This gives exactly the two parameters in (1.14).
-/

namespace SixVertexJams.Spectral

open Set Filter
open scoped Topology

noncomputable section

/-- The horizontal coordinate at height (y) of the tangent with tilt (l). -/
def tangentAtTilt (P : Parameters) (y l : ℝ) : ℝ :=
  tangentLine ((P.weights.c / P.weights.b) ^ 2) (secantMeanAtTilt P) y l

theorem tangentAtTilt_eq_secant_add (P : Parameters) (y l : ℝ) :
    tangentAtTilt P y l = secantMeanAtTilt P l + stepMean P.weights l * y :=
  rfl

theorem hasDerivAt_tangentAtTilt (P : Parameters) (y : ℝ) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (tangentAtTilt P y)
      (rowVariance ((P.weights.c / P.weights.b) ^ 2) l * (curveHeightAtTilt P l - y)) l := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have h := hasDerivAt_tangentLine (q := q) (y := y) hq hl (hasDerivAt_secantMeanAtTilt P hl)
  have hH := arcticHeight_mul_variance (F₂ := secantMeanDerivativeAtTilt P) hq hl
  rw [← curveHeightAtTilt_eq_arcticHeight P hl] at hH
  apply h.congr_deriv
  rw [← hH]
  ring

theorem continuousOn_tangentAtTilt (P : Parameters) (y : ℝ) :
    ContinuousOn (tangentAtTilt P y) (Ioi 0) :=
  fun _ hl => (hasDerivAt_tangentAtTilt P y hl).continuousAt.continuousWithinAt

theorem tangentAtTilt_curveTiltAtHeight (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    tangentAtTilt P y (curveTiltAtHeight P y) = arcticGraph P y := by
  rw [tangentAtTilt_eq_secant_add, arcticGraph, curveAbscissaAtTilt_identity P (curveTiltAtHeight_pos P hy),
    curveHeightAtTilt_curveTiltAtHeight P hy]

theorem tangentAtTilt_strictAntiOn_left (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    StrictAntiOn (tangentAtTilt P y) (Ioc 0 (curveTiltAtHeight P y)) := by
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) ((continuousOn_tangentAtTilt P y).mono fun _ h => h.1)
  intro l hl
  rw [interior_Ioc] at hl
  rw [(hasDerivAt_tangentAtTilt P y hl.1).deriv]
  refine mul_neg_of_pos_of_neg (rowVariance_pos hq hl.1) (sub_neg.mpr ?_)
  rw [← curveHeightAtTilt_curveTiltAtHeight P hy]
  exact curveHeightAtTilt_strictMonoOn P hl.1 (curveTiltAtHeight_pos P hy) hl.2

theorem tangentAtTilt_strictMonoOn_right (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    StrictMonoOn (tangentAtTilt P y) (Ici (curveTiltAtHeight P y)) := by
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hz := curveTiltAtHeight_pos P hy
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_tangentAtTilt P y).mono fun _ hl => hz.trans_le hl)
  intro l hl
  rw [interior_Ici] at hl
  have hPos := hz.trans hl
  rw [(hasDerivAt_tangentAtTilt P y hPos).deriv]
  refine mul_pos (rowVariance_pos hq hPos) (sub_pos.mpr ?_)
  rw [← curveHeightAtTilt_curveTiltAtHeight P hy]
  exact curveHeightAtTilt_strictMonoOn P hz hPos hl

theorem tendsto_stepMean_zeroRight (W : Weights) :
    Tendsto (stepMean W) (𝓝[>] (0 : ℝ)) atTop := by
  let q := (W.c / W.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos W.c_pos W.b_pos) _
  have hE : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.mono_left nhdsWithin_le_nhds
  have hD : Tendsto (fun l : ℝ => Real.exp l - 1) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [sub_self] using hE.sub_const 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with l hl
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hl)
  have hA : Tendsto (fun l => q * Real.exp l / (Real.exp l - 1 + q))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (hE.const_mul q).div ((hD.mono_right nhdsWithin_le_nhds).add_const q)
      (by simpa only [zero_add] using hq.ne')
    simpa only [mul_one, zero_add, div_self hq.ne'] using h
  have h := hA.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hD)
  refine h.congr fun l => ?_
  rw [stepMean_eq_rowSlope, rowSlope]
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev, q]
  ring

theorem tendsto_stepMean_atTop (W : Weights) : Tendsto (stepMean W) atTop (𝓝 0) := by
  let q := (W.c / W.b) ^ (2 : ℕ)
  have hE : Tendsto (fun l : ℝ => Real.exp l - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ) Real.tendsto_exp_atTop
  have hD : Tendsto (fun l : ℝ => Real.exp l - 1 + q) atTop atTop :=
    tendsto_atTop_add_const_right _ q hE
  have hB : Tendsto (fun l : ℝ => 1 + (Real.exp l - 1)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_inv_atTop_zero.comp hE).const_add 1
  have h := (hB.const_mul q).mul (tendsto_inv_atTop_zero.comp hD)
  rw [mul_one, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  have hL : Real.exp l - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hl)).ne'
  have he : 1 + (Real.exp l - 1)⁻¹ = Real.exp l * (Real.exp l - 1)⁻¹ := by
    field_simp [hL]
    ring
  rw [stepMean_eq_rowSlope, rowSlope]
  simp only [Function.comp_apply, he, div_eq_mul_inv, mul_inv_rev, q]
  ring

theorem tendsto_tangentAtTilt_zeroRight (P : Parameters) {y : ℝ} (hy : 0 < y) :
    Tendsto (tangentAtTilt P y) (𝓝[>] (0 : ℝ)) atTop := by
  have h := (tendsto_stepMean_zeroRight P.weights).atTop_mul_const hy
  apply tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with l hl
  rw [tangentAtTilt_eq_secant_add]
  exact le_add_of_nonneg_left (secantMeanAtTilt_pos_lt_one P hl).1.le

theorem tendsto_tangentAtTilt_atTop (P : Parameters) (y : ℝ) :
    Tendsto (tangentAtTilt P y) atTop (𝓝 1) := by
  have hY := (tendsto_curveHeightAtTilt_atTop P).const_sub y
  have h := (tendsto_curveAbscissaAtTilt_atTop P).add ((tendsto_stepMean_atTop P.weights).mul hY)
  rw [zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  rw [tangentAtTilt_eq_secant_add, curveAbscissaAtTilt_identity P hl]
  ring

/-- The smaller tangent parameter of (1.14). -/
theorem existsUnique_left_tangentTilt (P : Parameters) {x y : ℝ}
    (hy : y ∈ arcticHeightRange P) (hx : arcticGraph P y < x) :
    ∃! l : ℝ, l ∈ Ioo 0 (curveTiltAtHeight P y) ∧ tangentAtTilt P y l = x := by
  let z := curveTiltAtHeight P y
  have hz : 0 < z := curveTiltAtHeight_pos P hy
  have hNear : ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hL : ∀ᶠ l in 𝓝[>] (0 : ℝ), l < z := nhdsWithin_le_nhds (Iio_mem_nhds hz)
  obtain ⟨a, ha, haz, hxa⟩ := (hNear.and (hL.and
    ((tendsto_tangentAtTilt_zeroRight P hy.1).eventually_gt_atTop x))).exists
  have hc : ContinuousOn (tangentAtTilt P y) (Icc a z) :=
    (continuousOn_tangentAtTilt P y).mono (fun _ h => ha.trans_le h.1)
  have hzEq : tangentAtTilt P y z = arcticGraph P y := tangentAtTilt_curveTiltAtHeight P hy
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc' haz.le hc
    (show x ∈ Icc (tangentAtTilt P y z) (tangentAtTilt P y a) from ⟨hzEq ▸ hx.le, hxa.le⟩)
  have hlz : l < z := by
    refine lt_of_le_of_ne hl.2 ?_
    intro h
    rw [h, hzEq] at he
    exact hx.ne he
  have hl0 : 0 < l := ha.trans_le hl.1
  refine ⟨l, ⟨⟨hl0, hlz⟩, he⟩, ?_⟩
  rintro w ⟨hw, hwe⟩
  exact (tangentAtTilt_strictAntiOn_left P hy).injOn ⟨hw.1, hw.2.le⟩ ⟨hl0, hlz.le⟩ (hwe.trans he.symm)

/-- The larger tangent parameter of (1.14). -/
theorem existsUnique_right_tangentTilt (P : Parameters) {x y : ℝ}
    (hy : y ∈ arcticHeightRange P) (hx : arcticGraph P y < x) (h1 : x < 1) :
    ∃! l : ℝ, l ∈ Ioi (curveTiltAtHeight P y) ∧ tangentAtTilt P y l = x := by
  let z := curveTiltAtHeight P y
  have hz : 0 < z := curveTiltAtHeight_pos P hy
  obtain ⟨b, hzb, hxb⟩ := ((eventually_gt_atTop z).and
    ((tendsto_tangentAtTilt_atTop P y).eventually_const_lt h1)).exists
  have hc : ContinuousOn (tangentAtTilt P y) (Icc z b) :=
    (continuousOn_tangentAtTilt P y).mono (fun _ h => hz.trans_le h.1)
  have hzEq : tangentAtTilt P y z = arcticGraph P y := tangentAtTilt_curveTiltAtHeight P hy
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc hzb.le hc
    (show x ∈ Icc (tangentAtTilt P y z) (tangentAtTilt P y b) from ⟨hzEq ▸ hx.le, hxb.le⟩)
  have hlz : z < l := by
    refine lt_of_le_of_ne hl.1 ?_
    intro h
    rw [← h, hzEq] at he
    exact hx.ne he
  refine ⟨l, ⟨hlz, he⟩, ?_⟩
  rintro w ⟨hw, hwe⟩
  change z < w at hw
  exact (tangentAtTilt_strictMonoOn_right P hy).injOn hw.le hlz.le (hwe.trans he.symm)

end

end SixVertexJams.Spectral
