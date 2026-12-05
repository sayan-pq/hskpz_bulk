module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-! # Exact centered even moments of Poisson counts -/

noncomputable section
public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

private def poissonFallingSeries (r : ℝ≥0) (k n : ℕ) : ℝ :=
  (exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ))*(n.descFactorial k:ℝ)

private theorem poissonFallingSeries_shift (r : ℝ≥0) (k n : ℕ) :
    poissonFallingSeries r k (n+k) =
      (r:ℝ)^k*(exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) := by
  have h := Nat.factorial_mul_descFactorial (show k ≤ n+k by omega)
  rw [Nat.add_sub_cancel] at h
  have h' := congrArg (Nat.cast (R := ℝ)) h
  push_cast at h'
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hnk : ((n+k).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+k)
  have hDesc : ((n+k).descFactorial k:ℝ) ≠ 0 := by
    intro hc
    rw [hc,mul_zero] at h'
    exact hnk h'.symm
  unfold poissonFallingSeries
  rw [pow_add,← h']
  field_simp

private theorem summable_poissonFallingSeries (r : ℝ≥0) (k : ℕ) :
    Summable (poissonFallingSeries r k) := by
  apply (summable_nat_add_iff k).mp
  simpa only [poissonFallingSeries_shift] using ((hasSum_one_poissonMeasure r).mul_left ((r:ℝ)^k)).summable

/-- Descending factorials of a Poisson count have finite expectations. -/
theorem integrable_poisson_descFactorial (r : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n.descFactorial k:ℝ)) (poissonMeasure r) := by
  apply integrable_poissonMeasure_iff.mpr
  simp only [Real.norm_natCast]
  exact summable_poissonFallingSeries r k

/-- The factorial moment of order `k` equals the rate to the power `k`. -/
theorem integral_poisson_descFactorial (r : ℝ≥0) (k : ℕ) :
    (∫ n : ℕ, (n.descFactorial k:ℝ) ∂poissonMeasure r) = (r:ℝ)^k := by
  rw [integral_poissonMeasure' (integrable_poisson_descFactorial r k)]
  change (∑' n, poissonFallingSeries r k n) = _
  have hzero : (∑ n ∈ range k, poissonFallingSeries r k n) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [poissonFallingSeries,Nat.descFactorial_of_lt (mem_range.mp hn),Nat.cast_zero,mul_zero]
  rw [← (summable_poissonFallingSeries r k).sum_add_tsum_nat_add k,hzero,zero_add]
  simp_rw [poissonFallingSeries_shift]
  simpa only [mul_one] using ((hasSum_one_poissonMeasure r).mul_left ((r:ℝ)^k)).tsum_eq

private theorem cast_descFactorial_real (n k : ℕ) :
    (n.descFactorial k:ℝ) = ∏ i ∈ range k, ((n:ℝ)-(i:ℝ)) := by
  by_cases h : k ≤ n
  · rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    exact Nat.cast_sub ((mem_range.mp hi).le.trans h)
  · have hn : n < k := lt_of_not_ge h
    rw [Nat.descFactorial_of_lt hn,Nat.cast_zero]
    exact (prod_eq_zero (mem_range.mpr hn) (sub_self _)).symm

/-- The centered Poisson count has zero mean. -/
theorem integral_poisson_centered (r : ℝ≥0) :
    (∫ n : ℕ, (n:ℝ)-(r:ℝ) ∂poissonMeasure r) = 0 := by
  have hI : Integrable (fun n : ℕ ↦ (n:ℝ)) (poissonMeasure r) := by
    simpa only [Nat.descFactorial_one] using integrable_poisson_descFactorial r 1
  have h := integral_poisson_descFactorial r 1
  simp only [Nat.descFactorial_one,pow_one] at h
  rw [integral_sub hI (integrable_const _),h,integral_const,probReal_univ,one_smul,sub_self]

/-- The variance of a Poisson count equals its rate. -/
theorem integral_poisson_centered_pow_two (r : ℝ≥0) :
    (∫ n : ℕ, ((n:ℝ)-(r:ℝ))^2 ∂poissonMeasure r) = (r:ℝ) := by
  let f (q : ℕ) := (q.descFactorial 2:ℝ)
  let g (q : ℕ) := (1-2*(r:ℝ))*(q.descFactorial 1:ℝ)
  have he (q : ℕ) : ((q:ℝ)-(r:ℝ))^2 = f q+g q+(r:ℝ)^2 := by
    unfold f g
    simp only [cast_descFactorial_real,prod_range_succ]
    ring
  simp_rw [he]
  have hF : Integrable f (poissonMeasure r) := integrable_poisson_descFactorial r 2
  have hG : Integrable g (poissonMeasure r) :=
    (integrable_poisson_descFactorial r 1).const_mul (1-2*(r:ℝ))
  change (∫ n : ℕ, (f+g) n+(r:ℝ)^2 ∂poissonMeasure r) = _
  rw [integral_add (hF.add hG) (integrable_const _)]
  change (∫ n : ℕ, f n+g n ∂poissonMeasure r)+(∫ _ : ℕ, (r:ℝ)^2 ∂poissonMeasure r) = _
  rw [integral_add hF hG]
  unfold f g
  rw [integral_const_mul,integral_poisson_descFactorial,integral_poisson_descFactorial,
    integral_const,probReal_univ,one_smul]
  ring

private def centeredPoissonCoeffFour (r : ℝ) : ℕ → ℝ
  | 0 => r^4
  | 1 => -4*r^3+6*r^2-4*r+1
  | 2 => 6*r^2-12*r+7
  | 3 => 6-4*r
  | _ => 1

private def centeredPoissonCoeffSix (r : ℝ) : ℕ → ℝ
  | 0 => r^6
  | 1 => -6*r^5+15*r^4-20*r^3+15*r^2-6*r+1
  | 2 => 15*r^4-60*r^3+105*r^2-90*r+31
  | 3 => -20*r^3+90*r^2-150*r+90
  | 4 => 15*r^2-60*r+65
  | 5 => 15-6*r
  | _ => 1

private def centeredPoissonCoeffEight (r : ℝ) : ℕ → ℝ
  | 0 => r^8
  | 1 => -8*r^7+28*r^6-56*r^5+70*r^4-56*r^3+28*r^2-8*r+1
  | 2 => 28*r^6-168*r^5+490*r^4-840*r^3+868*r^2-504*r+127
  | 3 => -56*r^5+420*r^4-1400*r^3+2520*r^2-2408*r+966
  | 4 => 70*r^4-560*r^3+1820*r^2-2800*r+1701
  | 5 => -56*r^3+420*r^2-1120*r+1050
  | 6 => 28*r^2-168*r+266
  | 7 => 28-8*r
  | _ => 1

private theorem centeredPoissonPowFour_eq_sum (r : ℝ) (n : ℕ) :
    ((n:ℝ)-r)^4 = ∑ k ∈ range 5, centeredPoissonCoeffFour r k*(n.descFactorial k:ℝ) := by
  simp only [cast_descFactorial_real,sum_range_succ,prod_range_succ,centeredPoissonCoeffFour]
  ring

private theorem centeredPoissonPowEight_eq_sum (r : ℝ) (n : ℕ) :
    ((n:ℝ)-r)^8 = ∑ k ∈ range 9, centeredPoissonCoeffEight r k*(n.descFactorial k:ℝ) := by
  simp only [cast_descFactorial_real,sum_range_succ,prod_range_succ,centeredPoissonCoeffEight]
  ring

/-- The fourth centered moment is integrable. -/
theorem integrable_poisson_centered_pow_four (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ ((n:ℝ)-(r:ℝ))^4) (poissonMeasure r) := by
  simp_rw [centeredPoissonPowFour_eq_sum]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_poisson_descFactorial r k).const_mul _

/-- The eighth centered moment is integrable. -/
theorem integrable_poisson_centered_pow_eight (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ ((n:ℝ)-(r:ℝ))^8) (poissonMeasure r) := by
  simp_rw [centeredPoissonPowEight_eq_sum]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_poisson_descFactorial r k).const_mul _

/-- The fourth centered moment of a Poisson count is `r+3*r²`. -/
theorem integral_poisson_centered_pow_four (r : ℝ≥0) :
    (∫ n : ℕ, ((n:ℝ)-(r:ℝ))^4 ∂poissonMeasure r) = (r:ℝ)+3*(r:ℝ)^2 := by
  simp_rw [centeredPoissonPowFour_eq_sum]
  rw [integral_finsetSum _ (fun k _ ↦ (integrable_poisson_descFactorial r k).const_mul _)]
  simp_rw [integral_const_mul,integral_poisson_descFactorial]
  simp only [sum_range_succ,centeredPoissonCoeffFour]
  ring

/-- The eighth centered moment of a Poisson count is `r+119*r²+490*r³+105*r⁴`. -/
theorem integral_poisson_centered_pow_eight (r : ℝ≥0) :
    (∫ n : ℕ, ((n:ℝ)-(r:ℝ))^8 ∂poissonMeasure r) = (r:ℝ)+119*(r:ℝ)^2+490*(r:ℝ)^3+105*(r:ℝ)^4 := by
  simp_rw [centeredPoissonPowEight_eq_sum]
  rw [integral_finsetSum _ (fun k _ ↦ (integrable_poisson_descFactorial r k).const_mul _)]
  simp_rw [integral_const_mul,integral_poisson_descFactorial]
  simp only [sum_range_succ,centeredPoissonCoeffEight]
  ring

end HalfSpaceKPZ
