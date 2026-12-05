module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.MGFAnalytic

/-! # Gaussian integration by parts -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace HalfSpaceKPZ

private theorem hasDerivAt_centeredGaussianPDFReal (v : ℝ≥0) (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(z/(v:ℝ))*gaussianPDFReal 0 v z) z := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  have hP : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2*(v:ℝ))) (-(z/(v:ℝ))) z := by
    convert ((((hasDerivAt_id z).pow 2).neg).div_const (2*(v:ℝ))) using 1
    · rfl
    · simp only [id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one]
      by_cases hv : (v : ℝ) = 0
      · simp [hv]
      · field_simp
  convert hP.exp.const_mul ((√(2*π*(v:ℝ)))⁻¹) using 1
  ring

private theorem integrable_mul_centeredGaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 v)) :
    Integrable (fun x ↦ gaussianPDFReal 0 v x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ hv] at hf
  have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).mp hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using h

/-- Integration by parts for a centered Gaussian, assuming that the test,
its derivative, and its product with the coordinate are integrable. -/
theorem integral_mul_gaussianReal_eq_variance_mul_integral_deriv {v : ℝ≥0}
    {f f' : ℝ → ℝ} (hD : ∀ z, HasDerivAt f (f' z) z)
    (hI : Integrable f (gaussianReal 0 v)) (hI' : Integrable f' (gaussianReal 0 v))
    (hIz : Integrable (fun z ↦ z*f z) (gaussianReal 0 v)) :
    (∫ z, z*f z ∂gaussianReal 0 v) = (v:ℝ) * (∫ z, f' z ∂gaussianReal 0 v) := by
  by_cases hv : v = 0
  · simp [hv]
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  let g := gaussianPDFReal 0 v
  have hg : ∀ z, HasDerivAt (fun x ↦ g x*f x)
      (g z*f' z-(v:ℝ)⁻¹*(g z*(z*f z))) z := by
    intro z
    have h := (hasDerivAt_centeredGaussianPDFReal v z).mul (hD z)
    change HasDerivAt (fun x ↦ g x*f x) _ z at h
    convert h using 1
    change g z * f' z - (v:ℝ)⁻¹ * (g z * (z * f z)) =
      -(z/(v:ℝ)) * g z * f z + g z * f' z
    rw [div_eq_mul_inv]
    ring
  have hgI := integrable_mul_centeredGaussianPDFReal hv hI
  have hgI' := integrable_mul_centeredGaussianPDFReal hv hI'
  have hgIz := (integrable_mul_centeredGaussianPDFReal hv hIz).const_mul ((v:ℝ)⁻¹)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hg (hgI'.sub hgIz) hgI
  rw [integral_sub hgI' hgIz, integral_const_mul] at h
  have h₁ : (∫ z, f' z ∂gaussianReal 0 v) = ∫ z, g z * f' z :=
    integral_gaussianReal_eq_integral_smul hv
  have h₂ : (∫ z, z*f z ∂gaussianReal 0 v) = ∫ z, g z * (z*f z) :=
    integral_gaussianReal_eq_integral_smul hv
  rw [h₁,h₂]
  have h' := sub_eq_zero.mp h
  change (∫ z, g z * f' z) = (v:ℝ)⁻¹ * (∫ z, g z * (z * f z)) at h'
  rw [h', ←mul_assoc,mul_inv_cancel₀ hv',one_mul]

theorem integrable_pow_centeredGaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun z ↦ z^k) (gaussianReal 0 v) := by
  have h : Integrable (fun z ↦ z^k*exp (0*z)) (gaussianReal 0 v) :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (by simp) k
  simpa only [zero_mul,exp_zero,mul_one] using h

/-- The elementary recurrence for the moments of a centered Gaussian. -/
theorem integral_gaussianReal_pow_add_two (v : ℝ≥0) (k : ℕ) :
    (∫ z, z^(k+2) ∂gaussianReal 0 v) =
      (v:ℝ)*(k+1)*(∫ z, z^k ∂gaussianReal 0 v) := by
  have hD z : HasDerivAt (fun z : ℝ ↦ z^(k+1)) ((k+1:ℕ)*z^k) z := by
    simpa only [Nat.add_sub_cancel, id_eq, mul_one] using (hasDerivAt_id z).fun_pow (k+1)
  have hIz : Integrable (fun z ↦ z*z^(k+1)) (gaussianReal 0 v) := by
    simpa only [pow_succ', Nat.add_assoc] using integrable_pow_centeredGaussianReal v (k+2)
  have hId := integral_mul_gaussianReal_eq_variance_mul_integral_deriv hD
    (integrable_pow_centeredGaussianReal v (k+1))
    ((integrable_pow_centeredGaussianReal v k).const_mul ((k+1:ℕ):ℝ)) hIz
  simp only [integral_const_mul, ←pow_succ', Nat.add_assoc] at hId
  push_cast at hId
  rw [hId,mul_assoc]

theorem integral_gaussianReal_eighth (v : ℝ≥0) :
    (∫ z, z^8 ∂gaussianReal 0 v) = 105*(v:ℝ)^4 := by
  rw [show (8:ℕ) = 6+2 from rfl,integral_gaussianReal_pow_add_two,
    show (6:ℕ) = 4+2 from rfl,integral_gaussianReal_pow_add_two,
    show (4:ℕ) = 2+2 from rfl,integral_gaussianReal_pow_add_two,
    show (2:ℕ) = 0+2 from rfl,integral_gaussianReal_pow_add_two]
  simp only [pow_zero,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  push_cast
  ring

end HalfSpaceKPZ
