module

public import HalfSpaceKPZ.Polymer.WhittakerSpectralTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The ordered Gamma factors in the Sklyanin measure -/

public section

open Finset Real
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

/-- The pair of opposite inverse Gamma factors in the Sklyanin measure
reduces to the positive real hyperbolic-sine weight. -/
theorem sq_inv_norm_Gamma_pureImag_eq (x : ℝ) :
    (‖Complex.Gamma ((x:ℂ)*Complex.I)‖⁻¹)^2 = x*sinh (π*x)/π := by
  by_cases hx : x = 0
  · subst x
    have h0 : Complex.Gamma 0 = 0 := by simp
    simp [h0]
  let z := (x:ℂ)*Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
  have hzConj : -z = conj z := by unfold z; simp [map_mul,mul_neg]
  have hEq := Complex.Gamma_mul_Gamma_one_sub z
  rw [show 1-z = -z+1 by ring,Complex.Gamma_add_one _ (neg_ne_zero.mpr hz),
    show Complex.Gamma (-z) = conj (Complex.Gamma z) by rw [hzConj,Complex.Gamma_conj]] at hEq
  have hSin : ‖Complex.sin ((π:ℂ)*z)‖ = |sinh (π*x)| := by
    unfold z
    rw [← mul_assoc,← Complex.ofReal_mul,Complex.sin_mul_I,norm_mul,Complex.norm_I,mul_one,
      ← Complex.ofReal_sinh,Complex.norm_real,Real.norm_eq_abs]
  have hNorm : ‖Complex.Gamma z‖^2*|x| = π/|sinh (π*x)| := by
    have hn := congrArg norm hEq
    simp only [norm_mul,norm_neg,Complex.norm_conj,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,hSin] at hn
    have hZ : ‖z‖ = |x| := by unfold z; rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [hZ] at hn
    nlinarith only [hn]
  have hs : sinh (π*x) ≠ 0 := sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero hx)
  have hWeight : |x| * |sinh (π*x)| = x*sinh (π*x) := by
    by_cases hp : 0 ≤ x
    · rw [abs_of_nonneg hp,abs_of_nonneg (sinh_nonneg_iff.mpr (mul_nonneg pi_pos.le hp))]
    · rw [abs_of_neg (lt_of_not_ge hp),abs_of_neg (sinh_neg_iff.mpr (mul_neg_of_pos_of_neg pi_pos (lt_of_not_ge hp))),neg_mul_neg]
  have hp : ‖Complex.Gamma z‖^2*(|x| * |sinh (π*x)|/π) = 1 := by
    rw [← mul_div_assoc,← mul_assoc,hNorm]
    field_simp [pi_ne_zero,abs_ne_zero.mpr hs]
  change (‖Complex.Gamma z‖⁻¹)^2 = _
  rw [inv_pow,← hWeight]
  exact (eq_inv_of_mul_eq_one_right hp).symm

end HalfSpaceKPZ.Polymer
