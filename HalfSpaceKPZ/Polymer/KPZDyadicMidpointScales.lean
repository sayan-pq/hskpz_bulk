module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential

/-! # Summable scales for the midpoint Gaussian and force bounds -/

noncomputable section
public section

open Real Filter
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The reference midpoint variance before applying the scale `√2`. -/
@[expose] def kpzDyadicMidpointVariance (L : ℝ≥0) (n : ℕ) : ℝ≥0 := L/(2:ℝ≥0)^n/4

/-- The two equal midpoint allowances, for noise and conditional mean. -/
@[expose] def kpzDyadicMidpointAllowance (D : ℝ) (n : ℕ) : ℝ := D*((3:ℝ)/4)^n

/-- The tolerance for the dyadic chord defect, with its exact
physical diffusion factor. -/
@[expose] def kpzDyadicMidpointTolerance (L : ℝ≥0) (D : ℝ) : ℝ :=
  √2*(2*D+2*exp (1/2)*√((L:ℝ)/4))

theorem kpzDyadicMidpointAllowance_pos {D : ℝ} (hD : 0 < D) (n : ℕ) :
    0 < kpzDyadicMidpointAllowance D n := by unfold kpzDyadicMidpointAllowance; positivity

theorem sqrt_kpzDyadicMidpointVariance_le (L : ℝ≥0) (n : ℕ) :
    √(kpzDyadicMidpointVariance L n:ℝ) ≤ √((L:ℝ)/4)*((3:ℝ)/4)^n := by
  have hP : ((1:ℝ)/2)^n ≤ (((3:ℝ)/4)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hV : (kpzDyadicMidpointVariance L n:ℝ) = ((L:ℝ)/4)*((1:ℝ)/2)^n := by
    unfold kpzDyadicMidpointVariance
    push_cast
    rw [div_pow,one_pow]
    ring
  apply le_of_pow_le_pow_left₀ (n := 2) (by positivity) (by positivity)
  rw [sq_sqrt (NNReal.coe_nonneg _),mul_pow,sq_sqrt (by positivity),pow_right_comm ((3:ℝ)/4),hV]
  exact mul_le_mul_of_nonneg_left hP (by positivity)

theorem kpzDyadicMidpoint_threshold_le (L : ℝ≥0) (D : ℝ) (n : ℕ) :
    √2*(kpzDyadicMidpointAllowance D n+2*exp (1/2)*√(kpzDyadicMidpointVariance L n:ℝ)+
      kpzDyadicMidpointAllowance D n) ≤ kpzDyadicMidpointTolerance L D*((3:ℝ)/4)^n := by
  have h := mul_le_mul_of_nonneg_left (sqrt_kpzDyadicMidpointVariance_le L n)
    (show 0 ≤ 2*exp (1/2) by positivity)
  unfold kpzDyadicMidpointAllowance kpzDyadicMidpointTolerance
  calc
    _ ≤ √2*(D*((3:ℝ)/4)^n+2*exp (1/2)*(√((L:ℝ)/4)*((3:ℝ)/4)^n)+D*((3:ℝ)/4)^n) := by
      gcongr
    _ = _ := by ring

theorem kpzDyadicMidpointAllowance_sq_div_variance (L : ℝ≥0) (D : ℝ) (n : ℕ) :
    (kpzDyadicMidpointAllowance D n)^2/(2*(kpzDyadicMidpointVariance L n:ℝ)) =
      (2*D^2/(L:ℝ))*((9:ℝ)/8)^n := by
  unfold kpzDyadicMidpointAllowance kpzDyadicMidpointVariance
  push_cast
  rw [mul_pow,pow_right_comm ((3:ℝ)/4)]
  have he : ((9:ℝ)/8)^n = (((3:ℝ)/4)^2)^n*(2:ℝ)^n := by
    rw [← mul_pow]; norm_num
  rw [he]
  by_cases hL : (L:ℝ) = 0
  · simp [hL]
  · field_simp [hL]
    ring

theorem kpzDyadicMidpointVariance_div_allowance (L : ℝ≥0) (D : ℝ) (n : ℕ) :
    (kpzDyadicMidpointVariance L n:ℝ)/kpzDyadicMidpointAllowance D n =
      ((L:ℝ)/(4*D))*((2:ℝ)/3)^n := by
  unfold kpzDyadicMidpointAllowance kpzDyadicMidpointVariance
  push_cast
  have he : ((2:ℝ)/3)^n = (1:ℝ)/((2:ℝ)^n*((3:ℝ)/4)^n) := by
    rw [← mul_pow,show (1:ℝ)/((2*(3/4:ℝ))^n) = ((1:ℝ)/(2*(3/4)))^n by rw [div_pow,one_pow]]
    norm_num
  rw [he]
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hD]

private theorem exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    exp (-x) ≤ (k.factorial:ℝ)/x^k := by
  rw [exp_neg,← inv_div]
  exact (inv_le_inv₀ (exp_pos x) (by positivity)).2 (pow_div_factorial_le_exp x hx.le k)

/-- A summable geometric envelope after counting every dyadic cell. -/
theorem kpzDyadicMidpointGaussian_level_le {L : ℝ≥0} (hL : 0 < L) {D : ℝ} (hD : 0 < D) (n : ℕ) :
    (2:ℝ)^n*(2*exp (-(kpzDyadicMidpointAllowance D n)^2/(2*(kpzDyadicMidpointVariance L n:ℝ)))) ≤
      (2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8)*((2:ℝ)*(8/9)^8)^n := by
  let x := 2*D^2/(L:ℝ)
  have hx : 0 < x := by unfold x; positivity
  rw [neg_div,kpzDyadicMidpointAllowance_sq_div_variance]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_neg_le_factorial_div_pow (x := x*((9:ℝ)/8)^n) (by positivity) 8) (by norm_num)) (by positivity)).trans_eq ?_
  let q := ((9:ℝ)/8)^8
  have hq : 0 < q := by unfold q; positivity
  have he : (((9:ℝ)/8)^n)^8 = q^n := pow_right_comm _ _ _
  have hqn : ((8:ℝ)/9)^8 = q⁻¹ := by norm_num [q]
  change (2:ℝ)^n*(2*((Nat.factorial 8:ℝ)/(x*((9:ℝ)/8)^n)^8)) =
    (2*(Nat.factorial 8:ℝ)/x^8)*((2:ℝ)*((8:ℝ)/9)^8)^n
  rw [mul_pow,he,hqn,mul_pow,inv_pow]
  field_simp [hx.ne',hq.ne']

end HalfSpaceKPZ.Polymer
