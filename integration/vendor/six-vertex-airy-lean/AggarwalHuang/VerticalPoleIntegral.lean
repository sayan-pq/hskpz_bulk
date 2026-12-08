import AggarwalHuang.DysonVerticalContourShift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Truncated integrals of poles on a displaced vertical line
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology

noncomputable section

private theorem verticalPole_ne_zero (d e a : ℝ) (hd : d ≠ 0) :
    (d:ℂ)+((a-e:ℝ):ℂ)*I ≠ 0 := by
  intro h
  have hRe := congrArg Complex.re h
  exact hd (by simpa [Complex.add_re,Complex.mul_re] using hRe)

private theorem hasDerivAt_verticalPole_primitive (d e a : ℝ) (hd : d ≠ 0) :
    HasDerivAt (𝕜 := ℝ) (fun y : ℝ =>
      (Real.arctan ((y-e)/d):ℂ)-((Real.log (d^2+(y-e)^2)/2:ℝ):ℂ)*I)
      (((d:ℂ)+((a-e:ℝ):ℂ)*I)⁻¹) a := by
  have hY := (hasDerivAt_id a).sub_const e
  have hD : 0 < d^2+(a-e)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (sq_nonneg _)
  have hArc := ((hY.div_const d).arctan).ofReal_comp
  have hL := ((((hY.pow 2).const_add (d^2)).log hD.ne').div_const 2).ofReal_comp
  have h := hArc.sub (hL.mul_const I)
  let W := (d:ℂ)+((a-e:ℝ):ℂ)*I
  have hRe : W.re = d := by simp [W,Complex.add_re,Complex.mul_re]
  have hIm : W.im = a-e := by simp [W,Complex.add_im,Complex.mul_im]
  have hNormSq : Complex.normSq W = d^2+(a-e)^2 := by
    simp only [Complex.normSq_apply,hRe,hIm,pow_two]
  have hEq :
      (((1/(1+((a-e)/d)^2))*(1/d):ℝ):ℂ)-
        (((2*(a-e)/(d^2+(a-e)^2)/2:ℝ):ℂ))*I =
      W⁻¹ := by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Complex.inv_re,hRe,hNormSq]
      field_simp [hd,hD.ne']
    · simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,Complex.inv_im,hIm,hNormSq]
      ring
  simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply] at h
  rwa [hEq] at h

/-- The centered vertical integral of a simple pole is a real arctangent difference. -/
theorem integral_centered_vertical_inv (d e R : ℝ) (hd : d ≠ 0) :
    (∫ a : ℝ in e-R..e+R, ((d:ℂ)+((a-e:ℝ):ℂ)*I)⁻¹) =
      ((2*Real.arctan (R/d):ℝ):ℂ) := by
  have hC : Continuous (fun a : ℝ => ((d:ℂ)+((a-e:ℝ):ℂ)*I)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    exact fun a => verticalPole_ne_zero d e a hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => hasDerivAt_verticalPole_primitive d e a hd) (hC.intervalIntegrable _ _)]
  have hE : e+R-e=R := by ring
  have hE' : e-R-e= -R := by ring
  rw [hE,hE',neg_div,Real.arctan_neg,neg_sq]
  push_cast
  ring

/-- Only the sign of the horizontal displacement remains in the
limit of the centered simple-pole contour integral. -/
theorem tendsto_centered_vertical_inv_integral (d e : ℝ) (hd : d ≠ 0) :
    Tendsto (fun n : ℕ => ∫ a : ℝ in e-(n:ℝ)..e+(n:ℝ), ((d:ℂ)+((a-e:ℝ):ℂ)*I)⁻¹)
      atTop (𝓝 ((if 0<d then Real.pi else -Real.pi:ℝ):ℂ)) := by
  simp_rw [integral_centered_vertical_inv d e _ hd]
  have div_pos_tendsto (q : ℝ) (hq : 0<q) :
      Tendsto (fun n : ℕ => (n:ℝ)/q) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b*q)]
      with n hn
    exact (le_div_iff₀ hq).2 hn
  rcases lt_or_gt_of_ne hd with h | h
  · rw [if_neg h.not_gt]
    have hT : Tendsto (fun n : ℕ => (n:ℝ)/d) atTop atBot := by
      have h0 : Tendsto (fun n : ℕ => (n:ℝ)/(-d)) atTop atTop :=
        div_pos_tendsto (-d) (neg_pos.mpr h)
      have hh : Tendsto (fun n : ℕ => -((n:ℝ)/(-d))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp h0
      simpa only [div_neg,neg_neg] using hh
    have hA := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hT
    have ht := (hA.const_mul (2:ℝ)).ofReal
    have he : 2 * (-(Real.pi / 2)) = -Real.pi := by ring
    rw [he] at ht
    exact ht
  · rw [if_pos h]
    have hT : Tendsto (fun n : ℕ => (n:ℝ)/d) atTop atTop :=
      div_pos_tendsto d h
    have hA := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hT
    have ht := (hA.const_mul (2:ℝ)).ofReal
    have he : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [he] at ht
    exact ht

theorem integral_centered_vertical_inv_sq (d e R : ℝ) (hd : d ≠ 0) :
    (∫ a : ℝ in e-R..e+R, (((d:ℂ)+((a-e:ℝ):ℂ)*I)^2)⁻¹) =
      I*(((d:ℂ)+(R:ℂ)*I)⁻¹-((d:ℂ)+((-R:ℝ):ℂ)*I)⁻¹) := by
  let W (a : ℝ) := (d:ℂ)+((a-e:ℝ):ℂ)*I
  have hW (a : ℝ) : HasDerivAt W I a := by
    have h := ((((hasDerivAt_id a).sub_const e).ofReal_comp).mul_const I).const_add (d:ℂ)
    simpa only [id_eq,Complex.ofReal_one,one_mul,W] using h
  have hC : Continuous W := by unfold W; fun_prop
  have hNe (a : ℝ) : W a ≠ 0 := verticalPole_ne_zero d e a hd
  have hF (a : ℝ) : HasDerivAt (fun y => I*(W y)⁻¹) (((W a)^2)⁻¹) a := by
    have h := ((hasDerivAt_inv (hNe a)).scomp a (hW a)).const_mul I
    convert h using 1
    · rfl
    · rw [smul_eq_mul, mul_neg, mul_neg, ← mul_assoc, I_mul_I, neg_mul, one_mul, neg_neg]
  have hI := (((hC.pow 2).inv₀ (fun a => pow_ne_zero _ (hNe a))).intervalIntegrable (μ := volume)
    (e-R) (e+R))
  change (∫ a : ℝ in e-R..e+R, ((W a)^2)⁻¹) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hF a) hI]
  have hE : e+R-e=R := by ring
  have hE' : e-R-e= -R := by ring
  unfold W
  rw [hE,hE',mul_sub]

theorem tendsto_centered_vertical_inv_sq_integral (d e : ℝ) (hd : d ≠ 0) :
    Tendsto (fun n : ℕ => ∫ a : ℝ in e-(n:ℝ)..e+(n:ℝ), (((d:ℂ)+((a-e:ℝ):ℂ)*I)^2)⁻¹)
      atTop (𝓝 0) := by
  simp_rw [integral_centered_vertical_inv_sq d e _ hd]
  have hN (a : ℝ) : |a| ≤ ‖(d:ℂ)+(a:ℂ)*I‖ := by
    simpa [Complex.add_im,Complex.mul_im] using Complex.abs_im_le_norm ((d:ℂ)+(a:ℂ)*I)
  have hT (q : ℝ) (hq : |q|=1) :
      Tendsto (fun n : ℕ => (((d:ℂ)+((q*(n:ℝ):ℝ):ℂ)*I))⁻¹) atTop (𝓝 0) := by
    have hm : Tendsto (fun n : ℕ => ‖(d:ℂ)+((q*(n:ℝ):ℝ):ℂ)*I‖) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b]
        with n hn
      have h := hN (q*(n:ℝ))
      rw [abs_mul,hq,one_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
      exact hn.trans h
    apply squeeze_zero_norm' (a := fun n : ℕ => ‖(d:ℂ)+((q*(n:ℝ):ℝ):ℂ)*I‖⁻¹)
    · exact Eventually.of_forall fun n => by simp only [norm_inv,le_refl]
    · exact tendsto_inv_atTop_zero.comp hm
  have hP : Tendsto (fun n : ℕ => ((d:ℂ)+(n:ℂ)*I)⁻¹) atTop (𝓝 0) := by
    simpa only [one_mul,Complex.ofReal_natCast] using hT 1 (by norm_num)
  have hM : Tendsto (fun n : ℕ => ((d:ℂ)+((-(n:ℝ)):ℂ)*I)⁻¹) atTop (𝓝 0) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_natCast] using hT (-1) (by norm_num)
  simpa only [sub_self,mul_zero,Complex.ofReal_neg,Complex.ofReal_natCast] using
    (hP.sub hM).const_mul I

end
end AggarwalHuang
