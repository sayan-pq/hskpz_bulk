import AggarwalHuang.VerticalGraphPole
import AggarwalHuang.ComplexLogAnnulusBound
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Uniform finite-graph Cauchy bounds depend only on endpoint distance ratios -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem VerticalGraph.norm_integral_inv_le_log_annulus
    (G : VerticalGraph) (z : ℂ) (hOff : (G.path z.im).re ≠ z.re)
    {lo hi r R : ℝ} (hOrder : lo ≤ hi) (hr : 0 < r)
    (hLoL : r ≤ ‖G.path lo-z‖) (hLoU : ‖G.path lo-z‖ ≤ R)
    (hHiL : r ≤ ‖G.path hi-z‖) (hHiU : ‖G.path hi-z‖ ≤ R) :
    ‖∫ y in lo..hi,G.velocity y*(G.path y-z)⁻¹‖ ≤ Real.log R-Real.log r+3*Real.pi := by
  have hLog (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
      ‖Complex.log (u*(G.path hi-z))-Complex.log (v*(G.path lo-z))‖ ≤
        Real.log R-Real.log r+2*Real.pi :=
    norm_complex_log_sub_le_of_common_annulus hr
      (by simpa only [norm_mul,hu,one_mul] using hHiL)
      (by simpa only [norm_mul,hu,one_mul] using hHiU)
      (by simpa only [norm_mul,hv,one_mul] using hLoL)
      (by simpa only [norm_mul,hv,one_mul] using hLoU)
  by_cases hBelow : z.im ≤ lo
  · have hEq := (G.arc lo hi).integral_simplePole_of_slit hOrder z (-I) (neg_ne_zero.mpr I_ne_zero)
      (fun y hy => G.rotated_slit_upper z hOff (hBelow.trans hy.1))
    change (∫ y in lo..hi,G.velocity y*(G.path y-z)⁻¹)=_ at hEq
    rw [hEq]
    exact (hLog (-I) (-I) (by simp) (by simp)).trans (by linarith only [Real.pi_pos])
  by_cases hAbove : hi ≤ z.im
  · have hEq := (G.arc lo hi).integral_simplePole_of_slit hOrder z I I_ne_zero
      (fun y hy => G.rotated_slit_lower z hOff (hy.2.trans hAbove))
    change (∫ y in lo..hi,G.velocity y*(G.path y-z)⁻¹)=_ at hEq
    rw [hEq]
    exact (hLog I I norm_I norm_I).trans (by linarith only [Real.pi_pos])
  · have hEq := G.integral_inv_eq_sign_and_logs z hOff (le_of_not_ge hBelow) (le_of_not_ge hAbove)
    rw [hEq]
    have hSign : ‖if z.re < (G.path z.im).re then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I)‖ ≤ Real.pi := by
      split_ifs <;> simp only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos Real.pi_pos,norm_I,mul_one,le_refl]
    have hTri := norm_add_le
      (if z.re < (G.path z.im).re then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I))
      (Complex.log ((-I)*(G.path hi-z))-Complex.log (I*(G.path lo-z)))
    linarith only [hTri,hSign,hLog (-I) I (by simp) norm_I]

theorem VerticalGraph.norm_integral_inv_le_128
    (G : VerticalGraph) (z : ℂ) (hOff : (G.path z.im).re ≠ z.re)
    {lo hi r : ℝ} (hOrder : lo ≤ hi) (hr : 0 < r)
    (hLoL : r ≤ ‖G.path lo-z‖) (hLoU : ‖G.path lo-z‖ ≤ 100*r)
    (hHiL : r ≤ ‖G.path hi-z‖) (hHiU : ‖G.path hi-z‖ ≤ 100*r) :
    ‖∫ y in lo..hi,G.velocity y*(G.path y-z)⁻¹‖ ≤ 128 := by
  have h := G.norm_integral_inv_le_log_annulus z hOff hOrder hr hLoL hLoU hHiL hHiU
  rw [Real.log_mul (by norm_num : (100:ℝ) ≠ 0) hr.ne'] at h
  have hLog : Real.log (100:ℝ) ≤ 99 := by
    have hL := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)
    linarith only [hL]
  linarith only [h,hLog,Real.pi_lt_four]

end
end AggarwalHuang
