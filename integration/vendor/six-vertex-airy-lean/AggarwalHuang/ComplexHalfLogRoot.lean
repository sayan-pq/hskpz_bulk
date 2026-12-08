import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A holomorphic square root near one with a relative error bound
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

def halfLogRoot (z : ℂ) : ℂ := Complex.exp (Complex.log z/2)

theorem halfLogRoot_sq {z : ℂ} (hz : z ≠ 0) : halfLogRoot z^2 = z := by
  rw [halfLogRoot,pow_two,← Complex.exp_add,
    show Complex.log z/2+Complex.log z/2 = Complex.log z by ring,Complex.exp_log hz]

theorem halfLogRoot_re_nonneg (z : ℂ) : 0 ≤ (halfLogRoot z).re := by
  rw [halfLogRoot,Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  have hArg : (Complex.log z/2).im = Complex.arg z/2 := by
    norm_num [Complex.div_im,Complex.log_im]
  rw [hArg]
  apply Real.cos_nonneg_of_mem_Icc
  have hLo := Complex.neg_pi_lt_arg z
  have hHi := Complex.arg_le_pi z
  constructor <;> linarith only [hLo,hHi]

theorem norm_halfLogRoot_sub_one_le {z : ℂ} (hz : z ≠ 0) :
    ‖halfLogRoot z-1‖ ≤ ‖z-1‖ := by
  have hNorm : 1 ≤ ‖halfLogRoot z+1‖ := by
    have h := Complex.re_le_norm (halfLogRoot z+1)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith only [h,halfLogRoot_re_nonneg z]
  calc
    ‖halfLogRoot z-1‖ ≤ ‖halfLogRoot z-1‖*‖halfLogRoot z+1‖ :=
      le_mul_of_one_le_right (norm_nonneg _) hNorm
    _ = ‖z-1‖ := by rw [← norm_mul,show (halfLogRoot z-1)*(halfLogRoot z+1) = z-1 by
        calc
          _ = halfLogRoot z^2-1 := by ring
          _ = _ := by rw [halfLogRoot_sq hz]]

theorem hasDerivAt_halfLogRoot {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt halfLogRoot (halfLogRoot z*(z⁻¹/2)) z := by
  exact ((Complex.hasDerivAt_log hz).div_const 2).cexp

end
end AggarwalHuang
