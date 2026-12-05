module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A width sum with a square-root crossover -/

noncomputable section
public section

open Real
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- A finite sum of the width envelope is bounded independently of its
cutoff. The primitive is the bounded sequence
`√j/(1+√r*√j)`. -/
theorem sum_inv_sqrt_mul_one_add_le (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ j ∈ Finset.range m, (√((j:ℝ)+1)*(1+((j:ℝ)+1)*r))⁻¹) ≤ 4/√r := by
  let F (j : ℕ) := √(j:ℝ)/(1+√r*√(j:ℝ))
  have hR : 0 < √r := sqrt_pos.mpr hr
  have hStep (j : ℕ) : (√((j:ℝ)+1)*(1+((j:ℝ)+1)*r))⁻¹ ≤ 4*(F (j+1)-F j) := by
    let x := √((j:ℝ)+1)
    let y := √(j:ℝ)
    have hx : 0 < x := sqrt_pos.mpr (by positivity)
    have hy : 0 ≤ y := sqrt_nonneg _
    have hyx : y ≤ x := sqrt_le_sqrt (by norm_num)
    have hx₂ : x^2 = (j:ℝ)+1 := sq_sqrt (by positivity)
    have hy₂ : y^2 = (j:ℝ) := sq_sqrt (Nat.cast_nonneg _)
    have hN : 1 ≤ 2*x*(x-y) := by nlinarith only [hx₂,hy₂,sq_nonneg (x-y)]
    have hP : (1+√r*x)*(1+√r*y) ≤ 2*(1+((j:ℝ)+1)*r) := by
      calc
        _ ≤ (1+√r*x)^2 := by
          rw [pow_two]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left hyx hR.le]
        _ ≤ _ := by
          have hSq : (√r*x)^2 = ((j:ℝ)+1)*r := by rw [mul_pow,sq_sqrt hr.le,hx₂,mul_comm]
          nlinarith only [sq_nonneg (1-√r*x),hSq]
    have hxD : 0 < 1+√r*x := by positivity
    have hyD : 0 < 1+√r*y := by positivity
    have hF : F (j+1)-F j = (x-y)/((1+√r*x)*(1+√r*y)) := by
      unfold F
      rw [Nat.cast_add,Nat.cast_one]
      change x/(1+√r*x)-y/(1+√r*y) = _
      field_simp
      ring
    rw [hF,← one_div,← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (mul_pos hxD hyD)).mpr
    have hMul := mul_le_mul_of_nonneg_right hN (show 0 ≤ 2*(1+((j:ℝ)+1)*r) by positivity)
    change 1*((1+√r*x)*(1+√r*y)) ≤ 4*(x-y)*(x*(1+((j:ℝ)+1)*r))
    nlinarith only [hP,hMul]
  have hSum : (∑ j ∈ Finset.range m, (√((j:ℝ)+1)*(1+((j:ℝ)+1)*r))⁻¹) ≤ 4*F m := by
    induction m with
    | zero => simp [F]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,hStep j]
  refine hSum.trans ?_
  rw [show 4/√r = 4*(1/√r) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold F
  apply (div_le_div_iff₀ (by positivity) hR).mpr
  nlinarith

end HalfSpaceKPZ.Polymer
