module

public import HalfSpaceKPZ.Polymer.AiryNegativeDiagonalAsymptotic

/-! # The exact high-intensity asymptotic of the Airy counting trace -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology RealInnerProductSpace

namespace HalfSpaceKPZ.Polymer

private def airyTracePrimitive (x : ℝ) : ℝ :=
  (2/3:ℝ)*x*airyKernel x x+(1/3:ℝ)*airyAi x*deriv airyAi x

private theorem hasDerivAt_airyTracePrimitive (x : ℝ) :
    HasDerivAt airyTracePrimitive (airyKernel x x) x := by
  have ha := hasDerivAt_airyAi x
  have hb := hasDerivAt_deriv_airyAi x
  have hK : HasDerivAt (fun x ↦ airyKernel x x) (-(airyAi x)^2) x := by
    simp_rw [airyKernel_diag_eq_deriv]
    convert (hb.pow 2).sub ((hasDerivAt_id x).mul (ha.pow 2)) using 1
    · rfl
    · simp only [Nat.cast_ofNat,Pi.pow_apply,id_eq,one_mul]
      ring
  have h := (((hasDerivAt_id x).const_mul (2/3:ℝ)).mul hK).add
    ((ha.const_mul (1/3:ℝ)).mul hb)
  convert h using 1
  · rfl
  · simp only [id_eq,airyKernel_diag_eq_deriv]
    ring

private theorem tendsto_airyTracePrimitive_zero : Tendsto airyTracePrimitive atTop (𝓝 0) := by
  let K (x : ℝ) := x*airyKernel x x
  have hK : Tendsto K atTop (𝓝 0) := by
    have hBound : Tendsto (fun x : ℝ ↦ x*exp (-(2:ℝ)*x)) atTop (𝓝 0) := by
      simpa only [rpow_one,neg_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 2 (by norm_num))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hBound.const_mul (airyBoundConstant^2/2))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    unfold K
    rw [airyKernel_eq_inner,real_inner_self_eq_norm_sq,
      Real.norm_of_nonneg (mul_nonneg hx (sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (norm_airyFeature_sq_le x) hx).trans_eq ?_
    unfold airyDiagonalBound
    ring
  obtain ⟨C,hC,hD⟩ := exists_norm_deriv_airyAi_le_exp
  have hE : Tendsto (fun x : ℝ ↦ exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hAi : Tendsto airyAi atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) norm_airyAi_le
      (by simpa only [mul_zero] using hE.const_mul airyBoundConstant)
  have hAi' : Tendsto (deriv airyAi) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hD
      (by simpa only [mul_zero] using hE.const_mul C)
  have h := (hK.const_mul (2/3:ℝ)).add ((hAi.mul hAi').const_mul (1/3:ℝ))
  simp only [mul_zero,add_zero] at h
  refine h.congr fun x ↦ ?_
  unfold K airyTracePrimitive
  ring

/-- The counting trace over each upper ray has an exact diagonal formula. -/
theorem integral_airyKernel_diagonal_eq_primitive (x : ℝ) :
    (∫ y in Ioi x, airyKernel y y) =
      -(2/3:ℝ)*x*airyKernel x x-(1/3:ℝ)*airyAi x*deriv airyAi x := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y _ ↦ hasDerivAt_airyTracePrimitive y) (integrableOn_airyKernel_diagonal x)
    tendsto_airyTracePrimitive_zero
  rw [h]
  unfold airyTracePrimitive
  ring

private theorem abs_airyAi_mul_deriv_le_negative_diagonal {t : ℝ} (ht : 0 < t) :
    |airyAi (-t)*deriv airyAi (-t)| ≤ airyKernel (-t) (-t)/(2*sqrt t) := by
  rw [airyKernel_diag_eq_deriv]
  have h := sq_nonneg (sqrt t*|airyAi (-t)|-|deriv airyAi (-t)|)
  have hS := sqrt_pos_of_pos ht
  apply (le_div_iff₀ (by positivity : 0 < 2*sqrt t)).mpr
  rw [sub_sq,mul_pow,sq_sqrt ht.le,sq_abs,sq_abs] at h
  rw [abs_mul]
  nlinarith only [h]

/-- The mean Airy count above a negative cutoff differs from the
classical counting function by a uniformly bounded error. -/
theorem exists_airyKernel_negative_trace_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1,
      |(∫ x in Ioi (-t), airyKernel x x) - (2/(3*π))*t*sqrt t| ≤ C := by
  obtain ⟨c,B,_,hB,hLim,hErr⟩ := exists_tendsto_airyKernel_negative_diagonal_with_error
  have hc : c = 1/π := tendsto_nhds_unique hLim tendsto_airyKernel_negative_diagonal_div_sqrt
  obtain ⟨_,b,_,hb,hD⟩ := exists_airyKernel_negative_diagonal_bounds
  refine ⟨(2/3)*B+b/6,by positivity,fun t ht ↦ ?_⟩
  have hS := sqrt_pos_of_pos (zero_lt_one.trans_le ht)
  have hP : |airyAi (-t)*deriv airyAi (-t)| ≤ b/2 := by
    refine (abs_airyAi_mul_deriv_le_negative_diagonal (zero_lt_one.trans_le ht)).trans ?_
    refine (div_le_div_of_nonneg_right (hD t ht).2 (by positivity)).trans_eq ?_
    field_simp
  rw [integral_airyKernel_diagonal_eq_primitive]
  have hEq :
      -(2/3:ℝ)*(-t)*airyKernel (-t) (-t)-(1/3:ℝ)*airyAi (-t)*deriv airyAi (-t)-
        (2/(3*π))*t*sqrt t =
        (2/3:ℝ)*(t*(airyKernel (-t) (-t)-c*sqrt t))-(1/3:ℝ)*(airyAi (-t)*deriv airyAi (-t)) := by
    rw [hc]
    ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  have hE := hErr t ht
  rw [abs_mul] at hE
  simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)] at ⊢ hP
  calc
    _ ≤ (2/3:ℝ)*B+(1/3:ℝ)*(b/2) := by gcongr
    _ = _ := by ring

/-- The counting trace above `-t` is asymptotic to `2/(3π)·t√t`. -/
theorem tendsto_airyKernel_negative_trace_div_scale :
    Tendsto (fun t : ℝ ↦ (∫ x in Ioi (-t), airyKernel x x)/(t*sqrt t)) atTop (𝓝 (2/(3*π))) := by
  obtain ⟨_,b,_,_,hB⟩ := exists_airyKernel_negative_diagonal_bounds
  let E (t : ℝ) := (1/3:ℝ)*airyAi (-t)*deriv airyAi (-t)/(t*sqrt t)
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (b/6))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have hp := zero_lt_one.trans_le ht
    have hS := sqrt_pos_of_pos hp
    have hA : |airyAi (-t)*deriv airyAi (-t)| ≤ b/2 := by
      refine (abs_airyAi_mul_deriv_le_negative_diagonal hp).trans ?_
      refine (div_le_div_of_nonneg_right (hB t ht).2 (by positivity)).trans_eq ?_
      field_simp
    unfold E
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0 ≤ t*sqrt t),mul_assoc,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num))
      (by positivity)).trans ?_
    have hOne : 1 ≤ sqrt t := by simpa only [sqrt_one] using sqrt_le_sqrt ht
    rw [div_mul_eq_div_div,div_le_iff₀ hS]
    have hZ : 0 ≤ b/6*t⁻¹ := by positivity
    calc
      _ = b/6*t⁻¹ := by ring
      _ ≤ (b/6*t⁻¹)*sqrt t := le_mul_of_one_le_right hZ hOne
  have h := (tendsto_airyKernel_negative_diagonal_div_sqrt.const_mul (2/3:ℝ)).sub hE
  rw [sub_zero,show (2/3:ℝ)*(1/π) = 2/(3*π) by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold E
  rw [integral_airyKernel_diagonal_eq_primitive]
  field_simp [(sqrt_pos_of_pos ht).ne']

end HalfSpaceKPZ.Polymer
