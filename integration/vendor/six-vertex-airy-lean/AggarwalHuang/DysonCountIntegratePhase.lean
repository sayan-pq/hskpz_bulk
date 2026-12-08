import AggarwalHuang.DysonCenteredKernelPhase
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrating the observation variable in the separable Dyson kernel
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

theorem finiteDysonPhase_difference_shift_observation {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (s y : ℝ) (w z : ℂ) :
    finiteDysonPhase t y x w-finiteDysonPhase t y x z =
      (finiteDysonPhase t s x w-finiteDysonPhase t s x z)-
        ((y-s:ℝ):ℂ)*(w-z)/(t:ℂ) := by
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  unfold finiteDysonPhase
  push_cast
  field_simp [ht']
  ring

theorem norm_exp_dysonPhase_shift (t s y : ℝ) (w z : ℂ) :
    ‖Complex.exp (-((y-s:ℝ):ℂ)*(w-z)/(t:ℂ))‖ =
      Real.exp (-(y-s)*(w-z).re/t) := by
  rw [Complex.norm_exp,Complex.div_ofReal_re,← Complex.ofReal_neg,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- The complex decay factor in the observation variable contributes
a second resolvent pole after half-line integration. -/
theorem integral_exp_dysonPhase_shift_Ioi {t : ℝ} (ht : 0 < t) (s : ℝ) {w z : ℂ}
    (h : 0 < (w-z).re) :
    (∫ y : ℝ in Ioi s, Complex.exp (-((y-s:ℝ):ℂ)*(w-z)/(t:ℂ))) = (t:ℂ)/(w-z) := by
  let a := -(w-z)/(t:ℂ)
  have ha : a.re < 0 := by unfold a; rw [Complex.div_ofReal_re,Complex.neg_re]; exact div_neg_of_neg_of_pos (neg_neg_of_pos h) ht
  have hEq (y : ℝ) :
      Complex.exp (-((y-s:ℝ):ℂ)*(w-z)/(t:ℂ))= Complex.exp (a*(y:ℂ))/Complex.exp (a*(s:ℂ)) := by
    rw [← Complex.exp_sub]
    congr 1
    unfold a
    push_cast
    ring
  simp_rw [hEq]
  rw [integral_div,integral_exp_mul_complex_Ioi ha]
  have hz : w-z ≠ 0 := by intro he; rw [he,Complex.zero_re] at h; exact (lt_irrefl 0) h
  have ha0 : a ≠ 0 := by
    intro h
    rw [h,Complex.zero_re] at ha
    exact (lt_irrefl 0) ha
  field_simp [Complex.exp_ne_zero,ha0,hz,Complex.ofReal_ne_zero.mpr ht.ne']
  unfold a
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

end
end AggarwalHuang
