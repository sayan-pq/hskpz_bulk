import AggarwalHuang.AiryCoarseReferenceAlgebra
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The lower-reference margin for the literal coarse constant

The coefficient `A₀=2A²+B+3` leaves positive room for both the actual
bottom-bridge fluctuation `4 sqrt(A)` and the Airy arch.  No enlargement
of the paper's constant is needed.
-/

namespace AggarwalHuang

noncomputable section

theorem four_mul_sqrt_le_three_halves_sq_add_eight_thirds {A : ℝ} (hA : 0 ≤ A) :
    4*Real.sqrt A ≤ (3/2:ℝ)*A^2+8/3 := by
  nlinarith only [Real.sq_sqrt hA,sq_nonneg (Real.sqrt A-1),sq_nonneg (A-2/3)]

theorem coarse_lower_airy_arch_le {A B : ℝ} (hB : 0 ≤ B) :
    9*Real.pi^2*A^2/(64*(2*A^2+B+3)^3) ≤ A^2/12 := by
  let H := 2*A^2+B+3
  have hH : 3 ≤ H := by dsimp only [H]; nlinarith only [sq_nonneg A,hB]
  have hH0 : 0 < H := by linarith only [hH]
  have hCube : (27:ℝ) ≤ H^3 := by
    simpa only [show (3:ℝ)^3=27 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) hH 3
  have hPi : Real.pi^2 ≤ 16 := by nlinarith only [Real.pi_le_four,Real.pi_pos]
  change 9*Real.pi^2*A^2/(64*H^3) ≤ A^2/12
  apply (div_le_iff₀ (by positivity : 0 < 64*H^3)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hPi (sq_nonneg A),
    mul_le_mul_of_nonneg_right hCube (sq_nonneg A)]

/-- A uniform positive margin remains after paying for the actual
bottom fluctuation and the exact Airy arch. -/
theorem coarse_lower_airy_margin_with_gap {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    4*Real.sqrt A+9*Real.pi^2*A^2/(64*(2*A^2+B+3)^3)+1/3 ≤ 2*A^2+3 := by
  nlinarith only [four_mul_sqrt_le_three_halves_sq_add_eight_thirds hA,
    coarse_lower_airy_arch_le (A:=A) hB,sq_nonneg A]

theorem coarse_lower_airy_margin {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    4*Real.sqrt A+9*Real.pi^2*A^2/(64*(2*A^2+B+3)^3) ≤ 2*A^2+3 := by
  linarith only [coarse_lower_airy_margin_with_gap hA hB]

end
end AggarwalHuang
