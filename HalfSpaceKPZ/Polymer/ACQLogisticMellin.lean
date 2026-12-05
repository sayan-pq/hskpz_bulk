module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import HalfSpaceKPZ.Polymer.AiryCrossover
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Mellin–Barnes factor for the real logistic weight -/

public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem complex_betaIntegral_Ioo (z w : ℂ) :
    Complex.betaIntegral z w =
      ∫ t in Ioo (0:ℝ) 1, (t : ℂ)^(z-1)*(1-(t : ℂ))^(w-1) := by
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- The Laplace transform on the strip 0 < Re z < 1 of the reversed
logistic function is the sine factor in the contour kernel. -/
theorem integral_sigmoid_neg_mul_cexp_eq_pi_div_sin {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1) :
    (∫ x : ℝ, (sigmoid (-x) : ℂ) * Complex.exp (z * (x : ℂ))) =
      (π : ℂ) / Complex.sin ((π : ℂ) * z) := by
  have hβ : Complex.betaIntegral z (1-z) = (π : ℂ) / Complex.sin ((π : ℂ) * z) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div z (1-z) h₀ (by simpa using sub_pos.mpr h₁),
      show z+(1-z) = 1 by ring,Complex.Gamma_one,div_one,Complex.Gamma_mul_Gamma_one_sub]
  rw [← hβ,complex_betaIntegral_Ioo]
  have hI := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ))
    MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_sigmoid x).hasDerivWithinAt)
    sigmoid_injective.injOn
    (fun y ↦ (y : ℂ)^(z-1)*(1-(y : ℂ))^((1-z)-1))
  rw [Set.image_univ,range_sigmoid,Measure.restrict_univ] at hI
  rw [hI]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let y := sigmoid x
  let b := 1-y
  have hy : 0 < y := sigmoid_pos _
  have hb : 0 < b := sub_pos.mpr (sigmoid_lt_one _)
  have hsig : sigmoid (-x) = b := sigmoid_neg x
  have hBlog : Real.log b = Real.log y - x := by
    rw [← hsig,← sigmoid_mul_rexp_neg,Real.log_mul hy.ne' (exp_ne_zero _),Real.log_exp]
    exact sub_eq_add_neg _ _ |>.symm
  have hEy : Complex.exp (Real.log y : ℂ) = (y : ℂ) := by rw [← Complex.ofReal_exp,Real.exp_log hy]
  have hEb : Complex.exp (Real.log b : ℂ) = (b : ℂ) := by rw [← Complex.ofReal_exp,Real.exp_log hb]
  change (sigmoid (-x) : ℂ) * Complex.exp (z*(x : ℂ)) =
    |y*b| • ((y : ℂ)^(z-1)*(1-(y : ℂ))^((1-z)-1))
  have hcast : 1 - (y : ℂ) = (b : ℂ) := by push_cast [b]; rfl
  rw [hsig,abs_of_pos (mul_pos hy hb),Complex.real_smul,Complex.ofReal_mul,hcast]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hb.ne')]
  rw [← Complex.ofReal_log hy.le,← Complex.ofReal_log hb.le]
  calc
    _ = Complex.exp ((Real.log b : ℂ)+z*(x : ℂ)) := by rw [Complex.exp_add,hEb]
    _ = Complex.exp ((Real.log y : ℂ)+(Real.log b : ℂ)+
        ((Real.log y : ℂ)*(z-1)+(Real.log b : ℂ)*((1-z)-1))) := by
      congr 1
      push_cast [hBlog]
      ring
    _ = _ := by simp only [Complex.exp_add,hEy,hEb]

/-- The scaled sine factor, in the conventions of the real crossover kernel. -/
theorem integral_airyCrossoverWeight_mul_cexp_eq {κ : ℝ} (hκ : 0 < κ) {z : ℂ}
    (h₀ : 0 < z.re) (h₁ : z.re < 1) :
    (∫ r : ℝ, (airyCrossoverWeight κ r : ℂ) * Complex.exp (-(κ : ℂ)*z*(r : ℂ))) =
      (κ : ℂ)⁻¹ * ((π : ℂ) / Complex.sin ((π : ℂ) * z)) := by
  have h := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ (sigmoid (-x) : ℂ)*Complex.exp (z*(x : ℂ))) (-κ)
  rw [abs_inv,abs_neg,abs_of_pos hκ,integral_sigmoid_neg_mul_cexp_eq_pi_div_sin h₀ h₁] at h
  simp only [Complex.real_smul,Complex.ofReal_inv] at h
  rw [← h]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  have hw : airyCrossoverWeight κ r = sigmoid (-(-κ*r)) := by
    simp only [airyCrossoverWeight,sigmoid_def,neg_neg]
  have harg : -(κ : ℂ)*z*(r : ℂ) = z*((-κ*r : ℝ) : ℂ) := by
    push_cast
    ring
  dsimp only
  rw [hw,harg]

end HalfSpaceKPZ.Polymer
