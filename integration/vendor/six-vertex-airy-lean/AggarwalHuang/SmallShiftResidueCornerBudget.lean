import AggarwalHuang.ExponentialDoublePoleCoreBound
import AggarwalHuang.CurveDoublePoleLogCrossratio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Polynomial separation gives logarithmic residue corner bounds -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

theorem abs_log_le_of_power_interval {P d : ℝ} {k : ℕ} (hP : 0 < P)
    (hLower : (P^k)⁻¹ ≤ d) (hUpper : d ≤ P^k) : |Real.log d| ≤ (k:ℝ)*Real.log P := by
  have hd : 0 < d := (inv_pos.mpr (pow_pos hP _)).trans_le hLower
  have hL := Real.log_le_log (inv_pos.mpr (pow_pos hP k)) hLower
  have hU := Real.log_le_log hd hUpper
  rw [Real.log_inv,Real.log_pow] at hL
  rw [Real.log_pow] at hU
  exact abs_le.mpr ⟨by linarith,hU⟩

theorem small_shift_residue_corner_log_budget {P t d e : ℝ}
    (hP : 1000000 ≤ P) (ht : 0 < t) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hDL : (10000*P^10)⁻¹/(128*P^5) ≤ d) (hDU : d ≤ 6*P)
    (hEL : (4*P)⁻¹ ≤ e) (hEU : e ≤ 6*P) :
    let δ := (10000*P^10)⁻¹/t
    0 < δ ∧ δ*d ≤ 1 ∧ δ*e ≤ 1 ∧
      |Real.log δ| ≤ 12*Real.log P ∧ |Real.log d| ≤ 17*Real.log P ∧
        |Real.log e| ≤ 2*Real.log P := by
  intro δ
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hΔ : 0 < (10000*P^10)⁻¹ := by positivity
  have hδ : 0 < δ := div_pos hΔ ht
  have hδEq : δ = 1/(10000*P^10*t) := by
    dsimp only [δ]
    field_simp
  have hδUpper : δ ≤ (10000*P^10)⁻¹*P := by
    dsimp only [δ]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hInv hΔ.le
  have hP2P10 : P^2 ≤ P^10 := pow_le_pow_right₀ hP1 (by norm_num)
  have hSmall (f : ℝ) (hf : f ≤ 6*P) : δ*f ≤ 1 := by
    have hMul := mul_le_mul_of_nonneg_left hf hδ.le
    have hUpper := mul_le_mul_of_nonneg_right hδUpper (by positivity : 0 ≤ 6*P)
    have hLast : (10000*P^10)⁻¹*P*(6*P) ≤ 1 := by
      rw [show (10000*P^10)⁻¹*P*(6*P) = (6*P^2)/(10000*P^10) by field_simp]
      apply (div_le_one (by positivity : 0 < 10000*P^10)).mpr
      nlinarith only [hP2P10,pow_nonneg hP0.le 10]
    exact hMul.trans (hUpper.trans hLast)
  have hδLow : (P^12)⁻¹ ≤ δ := by
    rw [hδEq]
    rw [one_div]
    apply inv_anti₀ (by positivity : 0 < 10000*P^10*t)
    calc
      10000*P^10*t ≤ P*P^10*t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : (10000:ℝ) ≤ P) (pow_nonneg hP0.le 10)) ht.le
      _ ≤ P*P^10*P := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = P^12 := by ring
  have hδHigh : δ ≤ P^12 := by
    have hδP : δ ≤ P := by
      have hΔOne : (10000*P^10)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith [(one_le_pow₀ hP1 : (1:ℝ) ≤ P^10)])
      exact hδUpper.trans ((mul_le_mul_of_nonneg_right hΔOne hP0.le).trans_eq (one_mul P))
    exact hδP.trans (by simpa only [pow_one] using pow_le_pow_right₀ hP1 (by norm_num : (1:ℕ) ≤ 12))
  have hdLow : (P^17)⁻¹ ≤ d := by
    have hDen : 1280000*P^15 ≤ P^17 := by
      calc
        _ ≤ P^2*P^15 := mul_le_mul_of_nonneg_right (by nlinarith only [hP,sq_nonneg (P-1000000)])
          (pow_nonneg hP0.le 15)
        _ = _ := by ring
    have hLow := inv_anti₀ (by positivity : 0 < 1280000*P^15) hDen
    have hIdentity : (10000*P^10)⁻¹/(128*P^5) = (1280000*P^15)⁻¹ := by field_simp; ring
    exact hLow.trans (hIdentity ▸ hDL)
  have hUpper (f : ℝ) (hf : f ≤ 6*P) : f ≤ P^2 :=
    hf.trans (by nlinarith only [hP,mul_nonneg (show 0 ≤ P-6 by linarith) hP0.le])
  have heLow : (P^2)⁻¹ ≤ e :=
    (inv_anti₀ (by positivity : 0 < 4*P)
      (by nlinarith only [hP,mul_nonneg (show 0 ≤ P-4 by linarith) hP0.le])).trans hEL
  refine ⟨hδ,hSmall d hDU,hSmall e hEU,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using abs_log_le_of_power_interval hP0 hδLow hδHigh
  · exact abs_log_le_of_power_interval hP0 hdLow
      ((hUpper d hDU).trans (pow_le_pow_right₀ hP1 (by norm_num : (2:ℕ) ≤ 17)))
  · exact abs_log_le_of_power_interval hP0 heLow (hUpper e hEU)

theorem small_shift_residue_corner_bounds {P t : ℝ} (hP : 1000000 ≤ P)
    (ht : 0 < t) (hT : t ≤ P) (hInv : t⁻¹ ≤ P) {w z : ℂ}
    (hDL : (10000*P^10)⁻¹/(128*P^5) ≤ ‖w-z‖) (hDU : ‖w-z‖ ≤ 6*P)
    (hEL : (4*P)⁻¹ ≤ ‖w-conj z‖) (hEU : ‖w-conj z‖ ≤ 6*P) :
    |curveLogDistanceRatio w z| ≤ 19*Real.log P ∧
    ‖curveExponentialPrimitiveReflectionDifference ((10000*P^10)⁻¹/t) w z‖ ≤ 1000*Real.log P := by
  obtain ⟨hδ,hSmall,hSmallStar,hδLog,hLog,hLogStar⟩ :=
    small_shift_residue_corner_log_budget hP ht hT hInv hDL hDU hEL hEU
  have hP0 : 0 < P := by linarith
  have hNo : w ≠ z := sub_ne_zero.mp (norm_ne_zero_iff.mp
    (ne_of_gt ((by positivity : 0 < (10000*P^10)⁻¹/(128*P^5)).trans_le hDL)))
  have hNoStar : w ≠ conj z := sub_ne_zero.mp (norm_ne_zero_iff.mp
    (ne_of_gt ((by positivity : 0 < (4*P)⁻¹).trans_le hEL)))
  constructor
  · have hAbs : |Real.log ‖w-z‖-Real.log ‖w-conj z‖| ≤
        |Real.log ‖w-z‖|+|Real.log ‖w-conj z‖| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (Real.log ‖w-z‖) (-Real.log ‖w-conj z‖)
    exact hAbs.trans (by linarith)
  · have hF := norm_curveExponentialPrimitiveReflectionDifference_le_of_log_bounds
      hδ hNo hNoStar hSmall hSmallStar hδLog hLog hLogStar
    have hExp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hLogP : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (hExp.trans (by linarith))
    nlinarith only [hF,hExp,Real.pi_lt_four.le,hLogP]

end
end AggarwalHuang
