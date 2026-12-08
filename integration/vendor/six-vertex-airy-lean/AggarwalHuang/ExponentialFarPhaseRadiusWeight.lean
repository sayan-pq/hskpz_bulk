import AggarwalHuang.ExponentialQuarticPoleMoment
import AggarwalHuang.DysonMixedSteepPolePair

/-!
# Factorized quartic weights for the genuine far phase radii
-/

namespace AggarwalHuang

noncomputable section

theorem far_phase_radius_quartic_factor_bound {q : ℝ} (hq : 0 < q) :
    Real.exp (-q)*(1+q)^4*(dysonBandPhaseInverseRadius q)⁻¹ ≤
      4*exponentialQuarticPoleWeight q := by
  have h := mul_le_mul_of_nonneg_left (inv_dysonBandPhaseInverseRadius_le hq)
    (by positivity : 0 ≤ Real.exp (-q)*(1+q)^4)
  exact h.trans_eq (by unfold exponentialQuarticPoleWeight;ring)

theorem far_phase_radius_quartic_one_envelope {q C : ℝ} (hq : 0 < q) :
    Real.exp (-q)*(4*C*(1+q))^4/dysonBandPhaseInverseRadius q ≤
      4*(4*C)^4*exponentialQuarticPoleWeight q := by
  have h := mul_le_mul_of_nonneg_left (far_phase_radius_quartic_factor_bound hq)
    (by positivity : 0 ≤ (4*C)^4)
  simp only [div_eq_mul_inv]
  convert h using 1 <;> ring

theorem far_phase_radius_quartic_two_envelope {q r C : ℝ} (hq : 0 < q) (hr : 0 < r) :
    Real.exp (-(q+r))*(4*C*(1+q)*(1+r))^4/
      (dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius r) ≤
      16*(4*C)^4*exponentialQuarticPoleWeight q*exponentialQuarticPoleWeight r := by
  have hrW : 0 ≤ Real.exp (-r)*(1+r)^4*(dysonBandPhaseInverseRadius r)⁻¹ := by
    have hS := (dysonBandPhaseInverseRadius_pos hr).le
    positivity
  have hProd := mul_le_mul (far_phase_radius_quartic_factor_bound hq)
    (far_phase_radius_quartic_factor_bound hr) hrW
    (by have h := exponentialQuarticPoleWeight_nonneg hq.le;positivity : 0 ≤ 4*exponentialQuarticPoleWeight q)
  have h := mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ (4*C)^4)
  rw [show -(q+r)=(-q)+(-r) by ring,Real.exp_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  convert h using 1 <;> ring

theorem far_phase_radius_quartic_three_envelope {q r s C : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    Real.exp (-(q+r+s))*(4*C*(1+q)*(1+r)*(1+s))^4/
      (dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius r*dysonBandPhaseInverseRadius s) ≤
      64*(4*C)^4*exponentialQuarticPoleWeight q*
        (exponentialQuarticPoleWeight r*exponentialQuarticPoleWeight s) := by
  have hrW : 0 ≤ Real.exp (-r)*(1+r)^4*(dysonBandPhaseInverseRadius r)⁻¹ := by
    have hS := (dysonBandPhaseInverseRadius_pos hr).le
    positivity
  have hsW : 0 ≤ Real.exp (-s)*(1+s)^4*(dysonBandPhaseInverseRadius s)⁻¹ := by
    have hS := (dysonBandPhaseInverseRadius_pos hs).le
    positivity
  have hQR := mul_le_mul (far_phase_radius_quartic_factor_bound hq)
    (far_phase_radius_quartic_factor_bound hr) hrW
    (by have h := exponentialQuarticPoleWeight_nonneg hq.le;positivity : 0 ≤ 4*exponentialQuarticPoleWeight q)
  have hQRS := mul_le_mul hQR (far_phase_radius_quartic_factor_bound hs) hsW
    (by
      have hQ := exponentialQuarticPoleWeight_nonneg hq.le
      have hR := exponentialQuarticPoleWeight_nonneg hr.le
      positivity : 0 ≤ (4*exponentialQuarticPoleWeight q)*(4*exponentialQuarticPoleWeight r))
  have h := mul_le_mul_of_nonneg_left hQRS (by positivity : 0 ≤ (4*C)^4)
  rw [show -(q+r+s)=((-q)+(-r))+(-s) by ring,Real.exp_add,Real.exp_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  convert h using 1 <;> ring

end
end AggarwalHuang
