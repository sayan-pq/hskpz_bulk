import AggarwalHuang.MorseLocalFarPairIntegral
import AggarwalHuang.PuncturedUpperHalfPlanePairBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A reflected Gaussian pole strip is controlled by the ordinary weighted pair -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section

def poleStripReflection (e : Bool) (z : ℂ) : ℂ := if e then conj z else z

def gaussianPoleStripKernel (F : ℂ → ℂ) (f V Z W : ℝ → ℂ) (τ : ℝ × ℝ → ℂ)
    (e : Bool) (p : ℝ × ℝ) : ℂ :=
  τ p * V p.1 * poleStripReflection e (W p.2) *
    (F (f p.1)/F (poleStripReflection e (Z p.2)))/(f p.1-poleStripReflection e (Z p.2))^2

theorem norm_gaussianPoleStripKernel_le_weighted_pair
    (F : ℂ → ℂ) (f V Z W : ℝ → ℂ) (β : ℝ → ℝ) (τ : ℝ × ℝ → ℂ)
    (e : Bool) (p : ℝ × ℝ)
    (hτ : ‖τ p‖ ≤ 1) (hBeta : β p.1 ≤ 1)
    (hw : 0 < (f p.1).im) (hz : 0 < (Z p.2).im) (hNe : f p.1 ≠ Z p.2)
    (hConj : ‖F (conj (Z p.2))‖=‖F (Z p.2)‖)
    (hRatio : ‖F (f p.1)/F (Z p.2)‖ ≤ 3*Real.exp (-p.2)) :
    ‖gaussianPoleStripKernel F f V Z W τ e p‖ ≤ 9*localFarPhaseWeightedPair f V Z W β p := by
  have hW : ‖poleStripReflection e (W p.2)‖=‖W p.2‖ := by cases e <;> simp [poleStripReflection]
  have hR : ‖F (f p.1)/F (poleStripReflection e (Z p.2))‖ ≤ 3*Real.exp (-p.2) := by
    cases e <;> simpa only [poleStripReflection,Bool.false_eq_true,↓reduceIte,norm_div,hConj] using hRatio
  have hDen : 0 < ‖f p.1-Z p.2‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hNe))
  have hDenLe : ‖f p.1-Z p.2‖^2 ≤ ‖f p.1-poleStripReflection e (Z p.2)‖^2 := by
    cases e
    · exact le_refl _
    · change ‖f p.1-Z p.2‖^2 ≤ ‖f p.1-conj (Z p.2)‖^2
      have h := upperHalfPlane_norm_square_gap (f p.1) (Z p.2)
      nlinarith only [h,mul_pos hw hz]
  have hNum : ‖τ p‖*‖V p.1‖*‖W p.2‖*
      ‖F (f p.1)/F (poleStripReflection e (Z p.2))‖ ≤
      3*Real.exp (-p.2)*(‖V p.1‖*‖W p.2‖) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hτ
      (mul_nonneg (norm_nonneg (V p.1)) (norm_nonneg (W p.2)))) hR
      (norm_nonneg _) (by positivity : 0 ≤ 1*(‖V p.1‖*‖W p.2‖))
    nlinarith only [h]
  have hPre : ‖gaussianPoleStripKernel F f V Z W τ e p‖ ≤
      3*Real.exp (-p.2)*(‖V p.1‖*‖W p.2‖/‖f p.1-Z p.2‖^2) := by
    calc
      _ = (‖τ p‖*‖V p.1‖*‖W p.2‖*‖F (f p.1)/F (poleStripReflection e (Z p.2))‖)/
          ‖f p.1-poleStripReflection e (Z p.2)‖^2 := by
            simp only [gaussianPoleStripKernel,norm_div,norm_mul,norm_pow,hW]
      _ ≤ (3*Real.exp (-p.2)*(‖V p.1‖*‖W p.2‖))/‖f p.1-poleStripReflection e (Z p.2)‖^2 :=
        div_le_div_of_nonneg_right hNum (sq_nonneg _)
      _ ≤ (3*Real.exp (-p.2)*(‖V p.1‖*‖W p.2‖))/‖f p.1-Z p.2‖^2 :=
        div_le_div_of_nonneg_left (by positivity) hDen hDenLe
      _ = _ := by ring
  have hExp : Real.exp (β p.1) ≤ 3 :=
    (Real.exp_le_exp.mpr hBeta).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hExpMul := mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg (-β p.1-p.2))
  rw [←Real.exp_add] at hExpMul
  have hExp' : 3*Real.exp (-p.2) ≤ 9*Real.exp (-β p.1-p.2) := by
    have hEq : β p.1+(-β p.1-p.2)= -p.2 := by ring
    rw [hEq] at hExpMul
    linarith only [hExpMul]
  have h := mul_le_mul_of_nonneg_right hExp'
    (by positivity : 0 ≤ ‖V p.1‖*‖W p.2‖/‖f p.1-Z p.2‖^2)
  exact hPre.trans (by simpa only [localFarPhaseWeightedPair,mul_assoc] using h)

end
end AggarwalHuang
