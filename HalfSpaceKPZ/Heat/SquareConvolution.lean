module

public import HalfSpaceKPZ.Heat.Kernels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square-integral estimates for chains of Gaussian heat kernels -/

public section

open MeasureTheory
open scoped NNReal

namespace HalfSpaceKPZ

/-- The spatial square-integral of a Gaussian heat kernel, as a function of its variance. -/
@[expose] noncomputable def heatKernelSquareMass (t : ℝ≥0) : ℝ :=
  (2 * √(Real.pi * (t : ℝ)))⁻¹

/-- Squaring a Gaussian heat kernel halves its variance, up to its square-integral mass. -/
theorem heatKernel_sq {t : ℝ≥0} (ht : t ≠ 0) (z : ℝ) :
    heatKernel t z ^ 2 = heatKernelSquareMass t * heatKernel (t / 2) z := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hπt : 0 < Real.pi * (t : ℝ) := by positivity
  have hscale : 2 * Real.pi * ((t : ℝ) / 2) = Real.pi * (t : ℝ) := by ring
  have hexp : -z ^ 2 / (2 * (t : ℝ)) + -z ^ 2 / (2 * (t : ℝ)) =
      -z ^ 2 / (2 * ((t : ℝ) / 2)) := by
    field_simp
    ring
  simp only [heatKernelSquareMass, heatKernel_apply, NNReal.coe_div, NNReal.coe_ofNat]
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), pow_two (Real.exp _), ← Real.exp_add,
    hexp, hscale, ← mul_assoc, ← mul_inv]
  congr 2
  calc
    _ = 2 * (√(Real.pi * (t : ℝ)) * √(Real.pi * (t : ℝ))) := by
      rw [Real.mul_self_sqrt hπt.le]
      ring
    _ = _ := (mul_assoc _ _ _).symm

theorem integral_heatKernel_sq {t : ℝ≥0} (ht : t ≠ 0) :
    (∫ z, heatKernel t z ^ 2) = heatKernelSquareMass t := by
  have hh : t / 2 ≠ 0 := by positivity
  simp_rw [heatKernel_sq ht]
  rw [integral_const_mul, integral_heatKernel hh, mul_one]

/-- Iterated spatial convolution of squared heat kernels with leading variances `ts`
and final variance `τ`. All variances are positive in the convolution identity. -/
noncomputable def squaredHeatKernelChain (τ : ℝ≥0) : List ℝ≥0 → ℝ → ℝ
  | [], z => heatKernel τ z ^ 2
  | t :: ts, z => ∫ u, heatKernel t u ^ 2 * squaredHeatKernelChain τ ts (z - u)

/-- Integrating the squared Gaussian chain gives the product of the individual
square masses times a Gaussian with half the total variance. -/
theorem squaredHeatKernelChain_eq {τ : ℝ≥0} (hτ : τ ≠ 0)
    (ts : List ℝ≥0) (hts : ∀ t ∈ ts, t ≠ 0) (z : ℝ) :
    squaredHeatKernelChain τ ts z =
      (ts.map heatKernelSquareMass).prod * heatKernelSquareMass τ *
        heatKernel ((ts.sum + τ) / 2) z := by
  induction ts generalizing z with
  | nil => simpa only [squaredHeatKernelChain, List.map_nil, List.prod_nil, List.sum_nil,
      zero_add, one_mul] using heatKernel_sq hτ z
  | cons t ts ih =>
    have ht : t ≠ 0 := hts t (List.mem_cons_self ..)
    have hh : (ts.sum + τ) / 2 ≠ 0 := by positivity
    have ht₂ : t / 2 ≠ 0 := by positivity
    have hu : t / 2 + (ts.sum + τ) / 2 = (t + ts.sum + τ) / 2 := by
      apply NNReal.eq
      push_cast
      ring
    simp only [squaredHeatKernelChain, List.map_cons, List.prod_cons, List.sum_cons]
    simp_rw [heatKernel_sq ht, ih (fun v hv ↦ hts v (List.mem_cons_of_mem t hv))]
    calc
      _ = (heatKernelSquareMass t * (ts.map heatKernelSquareMass).prod * heatKernelSquareMass τ) *
          (∫ u, heatKernel (t / 2) u * heatKernel ((ts.sum + τ) / 2) (z - u)) := by
        rw [← integral_const_mul]
        congr 1
        funext u
        ring
      _ = _ := by rw [integral_heatKernel_mul ht₂ hh, hu]

end HalfSpaceKPZ
