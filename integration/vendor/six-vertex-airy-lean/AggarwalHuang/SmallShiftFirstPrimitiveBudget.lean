import AggarwalHuang.ExponentialDoublePoleFirstPrimitiveBounds
import AggarwalHuang.DysonLogarithmicCountScale

/-! # A first-primitive endpoint budget after the local radius cancels -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem abs_log_norm_le_six_log_of_polynomial_annulus {P : ℝ} (hP : 2 ≤ P) {z : ℂ}
    (hLow : (P^2)⁻¹/10 ≤ ‖z‖) (hUp : ‖z‖ ≤ 6*P) : |Real.log ‖z‖| ≤ 6*Real.log P := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hL : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hN : 0 < ‖z‖ := (by positivity : 0 < (P^2)⁻¹/10).trans_le hLow
  have hLo := Real.log_le_log (by positivity : 0 < (P^2)⁻¹/10) hLow
  rw [Real.log_div (by positivity : (P^2)⁻¹ ≠ 0) (by norm_num),Real.log_inv,Real.log_pow] at hLo
  norm_num only [Nat.cast_ofNat] at hLo
  have hHi := Real.log_le_log hN hUp
  rw [Real.log_mul (by norm_num) hP0.ne'] at hHi
  have h10 : Real.log 10 ≤ 4*Real.log P := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ) ≤ 2^4)
    rw [Real.log_pow] at h
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hP
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,h2]
  have h6 : Real.log 6 ≤ 3*Real.log P := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<6) (by norm_num : (6:ℝ) ≤ 2^3)
    rw [Real.log_pow] at h
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hP
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,h2]
  exact abs_le.mpr ⟨by linarith only [hLo,h10],by linarith only [hHi,h6,hL]⟩

theorem mul_abs_log_le_one_of_pos_le_one {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    y*|Real.log y| ≤ 1 := by
  have hL : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h
  have hMul := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub,mul_inv_cancel₀ hy.ne',mul_one] at hMul
  rw [abs_of_nonpos hL]
  nlinarith only [hMul,hy]

theorem scaled_first_primitive_radius_log_budget {P R r δ : ℝ} (hP : 2 ≤ P)
    (hR : 0 ≤ R) (hRP : R ≤ P) (hRr : R ≤ 2*r) (hr : (P^2)⁻¹ ≤ r)
    (hδ : 0 < δ) (hδP : 6*δ*P ≤ 1) {z : ℂ}
    (hLow : r/10 ≤ ‖z‖) (hUp : ‖z‖ ≤ 6*P) :
    R*‖scaledExponentialDoublePolePrimitiveDeriv δ z‖ ≤ 200*Real.log P := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hr0 : 0 < r := hε.trans_le hr
  have hN : 0 < ‖z‖ := (by positivity : 0 < r/10).trans_le hLow
  have hz : z ≠ 0 := norm_ne_zero_iff.mp hN.ne'
  have hδP1 : δ*P ≤ 1 := by nlinarith only [hδP,mul_pos hδ hP0]
  have hδR : δ*R ≤ 1 := (mul_le_mul_of_nonneg_left hRP hδ.le).trans hδP1
  have hNorm : ‖(δ:ℂ)*z‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
    have h := mul_le_mul_of_nonneg_left hUp hδ.le
    nlinarith only [h,hδP]
  have hPrim := mul_le_mul_of_nonneg_left
    (norm_scaledExponentialDoublePolePrimitiveDeriv_le_local hδ hz hNorm) hR
  have hLogD := abs_log_norm_le_six_log_of_polynomial_annulus hP
    ((div_le_div_of_nonneg_right hr (by norm_num)).trans hLow) hUp
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hLogδ : δ*R*|Real.log δ| ≤ 1+Real.log P := by
    have hSplit : Real.log δ=Real.log (δ*P)-Real.log P := by rw [Real.log_mul hδ.ne' hP0.ne'];ring
    have hTri : |Real.log δ| ≤ |Real.log (δ*P)|+Real.log P := by
      rw [hSplit]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hLogP])
    have hMul := mul_le_mul_of_nonneg_left hTri (mul_nonneg hδ.le hR)
    have hRPlog := mul_le_mul_of_nonneg_right hRP (mul_nonneg hδ.le (abs_nonneg (Real.log (δ*P))))
    have hSmall := mul_abs_log_le_one_of_pos_le_one (mul_pos hδ hP0) hδP1
    have hPlog := mul_le_mul_of_nonneg_right hδR hLogP
    nlinarith only [hMul,hRPlog,hSmall,hPlog]
  have hLogZ : δ*R*|Real.log ‖(δ:ℂ)*z‖| ≤ 1+7*Real.log P := by
    have hEq : Real.log ‖(δ:ℂ)*z‖=Real.log δ+Real.log ‖z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,Real.log_mul hδ.ne' hN.ne']
    have hTri := abs_add_le (Real.log δ) (Real.log ‖z‖)
    rw [hEq]
    have hMul := mul_le_mul_of_nonneg_left hTri (mul_nonneg hδ.le hR)
    have hDScaled := mul_le_mul_of_nonneg_left hLogD (mul_nonneg hδ.le hR)
    have hPScaled := mul_le_mul_of_nonneg_right hδR (by positivity : 0 ≤ 6*Real.log P)
    nlinarith only [hMul,hDScaled,hPScaled,hLogδ]
  have hPole : R*(3/‖z‖) ≤ 60 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hN).mpr
    nlinarith only [hRr,hLow]
  have hπ : δ*R*(Real.pi+2) ≤ 6 := by
    have h := mul_le_mul_of_nonneg_left Real.pi_lt_four.le (mul_nonneg hδ.le hR)
    nlinarith only [h,hδR]
  have hL := dyson_log_two_le_log_count hP
  nlinarith only [hPrim,hLogZ,hPole,hπ,hL]

theorem plain_first_primitive_radius_budget {R r : ℝ} (hRr : R ≤ 2*r) {z : ℂ}
    (hr : 0 < r) (hLow : r/10 ≤ ‖z‖) : R*‖z⁻¹‖ ≤ 20 := by
  have hN : 0 < ‖z‖ := (by positivity : 0 < r/10).trans_le hLow
  rw [norm_inv,←div_eq_mul_inv]
  apply (div_le_iff₀ hN).mpr
  linarith only [hRr,hLow]

end
end AggarwalHuang
