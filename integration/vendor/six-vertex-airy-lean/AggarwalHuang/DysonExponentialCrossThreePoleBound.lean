import AggarwalHuang.DysonLeftGraphResidueKernels
import AggarwalHuang.GaussianObservationShiftRatio
import AggarwalHuang.DysonFarPhaseCoreDistance
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The exponential cross error reduces to the original Gaussian pair away from its core -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_exponential_cross_numerator_color_transfer {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) (c w : ℂ) :
    Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w=
    Complex.exp ((((a-b)/t:ℝ):ℂ)*(c-w))*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w := by
  let δ : ℂ := (((a-b)/t:ℝ):ℂ)
  let c₀ : ℂ := (((a+b)/2:ℝ):ℂ)
  have hConst : (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))= -δ*c₀ := by
    dsimp only [δ,c₀]
    push_cast
    ring
  have hE : Complex.exp (-δ*c₀)*Complex.exp (δ*c)*
      Complex.exp (-δ*(w-c₀))=Complex.exp (δ*(c-w)) := by
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    ring
  rw [hConst,gaussianInverseHeatIntegrand_observation_shift _ ht a b w]
  change Complex.exp (-δ*c₀)*Complex.exp (δ*c)*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w*
      Complex.exp (-δ*(w-c₀)))=_
  calc
    _ = (Complex.exp (-δ*c₀)*Complex.exp (δ*c)*Complex.exp (-δ*(w-c₀)))*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w := by ring
    _ = _ := by rw [hE]

theorem norm_exp_dyson_observation_core_tilt_le_three {t a b P : ℝ}
    (ht : 0 < t) (hP : 1 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) {c w : ℂ}
    (hCore : |c.re| ≤ 3*P) (hW : |w.re| ≤ 200*P^5) :
    ‖Complex.exp ((((a-b)/t:ℝ):ℂ)*(c-w))‖ ≤ 3 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP5 : P ≤ P^5 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hP (n := 4)) hP0.le
    nlinarith only [h]
  have hP6 : P^6 ≤ P^10 := pow_le_pow_right₀ hP (by norm_num)
  have hRe : |c.re-w.re| ≤ 203*P^5 :=
    (abs_sub _ _).trans (by linarith only [hCore,hW,hP5])
  have hδ : |(a-b)/t| ≤ (10000*P^10)⁻¹*P := by
    rw [abs_div,abs_of_pos ht,div_eq_mul_inv]
    exact mul_le_mul hShift hInv (inv_nonneg.mpr ht.le) (by positivity)
  have hBudget : ((10000*P^10)⁻¹*P)*(203*P^5) ≤ 1 := by
    rw [show ((10000*P^10)⁻¹*P)*(203*P^5)=(203*P^6)/(10000*P^10) by ring]
    apply (div_le_one (by positivity : 0 < 10000*P^10)).mpr
    nlinarith only [hP6,pow_nonneg hP0.le 10]
  have hAbs : |((a-b)/t)*(c.re-w.re)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hδ hRe (abs_nonneg _) (by positivity)).trans hBudget
  rw [Complex.norm_exp]
  have hExponent : ((((a-b)/t:ℝ):ℂ)*(c-w)).re ≤ 1 := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
      zero_mul,sub_zero]
    exact (le_abs_self _).trans hAbs
  exact (Real.exp_le_exp.mpr hExponent).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

theorem norm_dyson_exponential_three_pole_le_gaussian_pair {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) {w z c dw dz dc : ℂ} {r : ℝ}
    (hr : 0 < r) (hWC : r ≤ ‖w-c‖) (hZC : r ≤ ‖z-c‖)
    (hTilt : ‖Complex.exp ((((a-b)/t:ℝ):ℂ)*(c-w))‖ ≤ 3) :
    ‖dc*dw*dz*(Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*
      Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/
          ((w-c)*(w-z)*(c-z))‖ ≤
      (6/r)*‖dc‖*‖dw*dz*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/(w-z)^2‖ := by
  rw [dyson_exponential_cross_numerator_color_transfer x ht a b c w]
  let A := ‖dc‖*‖dw‖*‖dz‖*
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z‖
  have hA : 0 ≤ A := by dsimp only [A];positivity
  have hInv := inv_three_poles_le_far_pair_of_core_separation hr hWC hZC
  have hFirst := mul_le_mul_of_nonneg_left hTilt hA
  have hSecond := mul_le_mul_of_nonneg_left hInv (show 0 ≤ 3*A by positivity)
  simp only [norm_div,norm_mul,norm_pow,norm_sub_rev c z] at *
  calc
    _ = (A*‖Complex.exp ((((a-b)/t:ℝ):ℂ)*(c-w))‖)*
      (‖w-c‖*‖w-z‖*‖z-c‖)⁻¹ := by dsimp only [A];simp only [norm_div];ring
    _ ≤ (3*A)*(‖w-c‖*‖w-z‖*‖z-c‖)⁻¹ := by
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hFirst]) (by positivity)
    _ ≤ (3*A)*((2/r)*(‖w-z‖^2)⁻¹) := hSecond
    _ = _ := by dsimp only [A];simp only [norm_div];ring

end
end AggarwalHuang
