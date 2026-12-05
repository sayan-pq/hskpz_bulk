module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # Uniform decay of the reciprocal sine on a vertical strip -/

public section

open Real Set

namespace HalfSpaceKPZ.Polymer

theorem abs_sin_re_le_norm_complexSin (z : ℂ) : |sin z.re| ≤ ‖Complex.sin z‖ := by
  have h := Complex.abs_re_le_norm (Complex.sin z)
  have hRe : (Complex.sin z).re = sin z.re*cosh z.im := by
    rw [Complex.sin_eq]
    simp only [← Complex.ofReal_sin,← Complex.ofReal_cosh,← Complex.ofReal_cos,← Complex.ofReal_sinh,
      Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  rw [hRe,abs_mul,abs_of_nonneg (cosh_pos _).le] at h
  exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_cosh _)).trans h

private theorem sinh_abs_im_le_norm_complexSin (z : ℂ) : sinh |z.im| ≤ ‖Complex.sin z‖ := by
  unfold Complex.sin
  rw [norm_div,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,
    sinh_eq,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
  by_cases h : 0 ≤ z.im
  · have hE := (le_abs_self
      (‖Complex.exp (-z*Complex.I)‖-‖Complex.exp (z*Complex.I)‖)).trans
      (abs_norm_sub_norm_le (Complex.exp (-z*Complex.I)) (Complex.exp (z*Complex.I)))
    simpa [Complex.norm_exp,Complex.mul_re,abs_of_nonneg h] using hE
  · have hE := (le_abs_self
      (‖Complex.exp (z*Complex.I)‖-‖Complex.exp (-z*Complex.I)‖)).trans
      (abs_norm_sub_norm_le (Complex.exp (z*Complex.I)) (Complex.exp (-z*Complex.I)))
    simpa [Complex.norm_exp,Complex.mul_re,abs_of_neg (lt_of_not_ge h),norm_sub_rev] using hE

/-- On a closed real subinterval of `(-1,0)`, inverse sine decays
exponentially with the imaginary coordinate, uniformly in the real part. -/
theorem exists_norm_inv_sin_pi_mul_bound_Icc {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Icc a b →
      ‖(Complex.sin ((π:ℂ)*z))⁻¹‖ ≤ C*exp (-π*|z.im|) := by
  let f (x : ℝ) := |sin (π*x)|
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf.continuousOn
  have hfx : 0 < f x := by
    have hL : -π < π*x := by
      have hh := mul_lt_mul_of_pos_left (ha.trans_le hx.1) pi_pos
      linarith
    have hU : π*x < π := by
      have hh := mul_lt_mul_of_pos_left (hx.2.trans_lt hb) pi_pos
      linarith [pi_pos]
    apply abs_pos.mpr
    intro h
    have h0 := (sin_eq_zero_iff_of_lt_of_lt hL hU).mp h
    exact (mul_ne_zero pi_ne_zero (hx.2.trans_lt hb).ne) h0
  refine ⟨2+(f x)⁻¹,by positivity,?_⟩
  intro z hz
  let w := (π:ℂ)*z
  have hr : w.re = π*z.re := by simp [w,Complex.mul_re]
  have hi : |w.im| = π*|z.im| := by
    simp [w,Complex.mul_im,abs_mul,abs_of_pos pi_pos]
  have h₁ : f x ≤ ‖Complex.sin w‖ := (hmin hz).trans (by
    unfold f
    rw [← hr]
    exact abs_sin_re_le_norm_complexSin _)
  have h₂ := sinh_abs_im_le_norm_complexSin w
  have he : exp |w.im| ≤ 2*sinh |w.im|+1 := by
    rw [sinh_eq]
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg w.im))]
  have h₀ : ‖Complex.sin w‖* (f x)⁻¹ ≥ 1 := by
    apply (le_div_iff₀ hfx).mpr
    simpa only [one_mul,div_eq_mul_inv] using h₁
  have hW : exp |w.im| ≤ (2+(f x)⁻¹)*‖Complex.sin w‖ := by
    nlinarith only [he,h₂,h₀]
  rw [norm_inv,show -π*|z.im| = -(π*|z.im|) by ring]
  change ‖Complex.sin w‖⁻¹ ≤ (2+(f x)⁻¹)*exp (-(π*|z.im|))
  rw [← hi,exp_neg]
  have hpos := hfx.trans_le h₁
  have h : 1/‖Complex.sin w‖ ≤ (2+(f x)⁻¹)/exp |w.im| :=
    (div_le_div_iff₀ hpos (exp_pos |w.im|)).2 (by simpa only [one_mul] using hW)
  simpa only [div_eq_mul_inv,one_mul] using h

end HalfSpaceKPZ.Polymer
