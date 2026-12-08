import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Scalar Gaussian moments for polynomial heat evolution
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory Filter

noncomputable section

def gaussianMoment (n : ℕ) : ℝ := ∫ z, (z : ℝ) ^ n ∂gaussianReal 0 1

private def standardGaussianMGF (s : ℝ) : ℝ := Real.exp (s ^ 2 / 2)

private theorem hasDerivAt_standardGaussianMGF (s : ℝ) :
    HasDerivAt standardGaussianMGF (s * standardGaussianMGF s) s := by
  have h := (((hasDerivAt_id' s).pow 2).div_const 2).exp
  refine h.congr_deriv ?_
  unfold standardGaussianMGF
  simp only [Pi.pow_apply]
  ring

private theorem standardGaussianMGF_contDiff : ContDiff ℝ ⊤ standardGaussianMGF := by
  unfold standardGaussianMGF
  fun_prop

private theorem hasDerivAt_iterated_standardGaussianMGF (k : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv k standardGaussianMGF) (iteratedDeriv (k + 1) standardGaussianMGF s) s := by
  rw [iteratedDeriv_succ]
  exact (standardGaussianMGF_contDiff.differentiable_iteratedDeriv k (by simp) s).hasDerivAt

private theorem iterated_standardGaussianMGF_recurrence (k : ℕ) :
    iteratedDeriv (k + 2) standardGaussianMGF =
      fun s => s * iteratedDeriv (k + 1) standardGaussianMGF s +
        (k + 1 : ℕ) * iteratedDeriv k standardGaussianMGF s := by
  induction k with
  | zero =>
    funext s
    have hM : iteratedDeriv 1 standardGaussianMGF = fun s => s * standardGaussianMGF s := by
      funext u
      rw [show (1 : ℕ) = 0 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_zero]
      exact (hasDerivAt_standardGaussianMGF u).deriv
    change iteratedDeriv 2 standardGaussianMGF s = _
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, hM]
    have h := ((hasDerivAt_id' s).mul (hasDerivAt_standardGaussianMGF s)).deriv
    change deriv (fun y => y * standardGaussianMGF y) s = _ at h
    rw [h]
    simp only [iteratedDeriv_zero, Nat.zero_add, Nat.cast_one, one_mul]
    ring
  | succ k ih =>
    funext s
    change iteratedDeriv (k + 2 + 1) standardGaussianMGF s = _
    rw [iteratedDeriv_succ, ih]
    have h := (((hasDerivAt_id' s).mul (hasDerivAt_iterated_standardGaussianMGF (k + 1) s)).add
      ((hasDerivAt_iterated_standardGaussianMGF k s).const_mul ((k + 1 : ℕ) : ℝ))).deriv
    change deriv (fun y => y * iteratedDeriv (k + 1) standardGaussianMGF y +
      ((k + 1 : ℕ) : ℝ) * iteratedDeriv k standardGaussianMGF y) s = _ at h
    rw [h, show k + 1 + 1 = k + 2 by omega, ih]
    push_cast
    ring

theorem gaussianMoment_eq_iteratedDeriv (n : ℕ) :
    gaussianMoment n = iteratedDeriv n standardGaussianMGF 0 := by
  have hm : mgf id (gaussianReal 0 1) = standardGaussianMGF := by
    rw [mgf_id_gaussianReal]
    funext s
    simp [standardGaussianMGF]
  rw [← hm, iteratedDeriv_mgf_zero (by simp)]
  rfl

@[simp] theorem gaussianMoment_zero : gaussianMoment 0 = 1 := by
  simp [gaussianMoment]

@[simp] theorem gaussianMoment_one : gaussianMoment 1 = 0 := by
  simp [gaussianMoment]

theorem gaussianMoment_recurrence (n : ℕ) :
    gaussianMoment (n + 2) = (n + 1 : ℕ) * gaussianMoment n := by
  rw [gaussianMoment_eq_iteratedDeriv (n + 2), iterated_standardGaussianMGF_recurrence n,
    gaussianMoment_eq_iteratedDeriv n]
  simp

theorem gaussianMoment_odd (n : ℕ) : gaussianMoment (2 * n + 1) = 0 := by
  induction n with
  | zero => simpa using gaussianMoment_one
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, gaussianMoment_recurrence, ih, mul_zero]

theorem gaussianMoment_even (n : ℕ) :
    gaussianMoment (2 * n) = ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, gaussianMoment_recurrence, ih,
      show (2 * n + 2).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) by
        rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.factorial_succ (n := 2 * n)], pow_succ, Nat.factorial_succ (n := n)]
    push_cast
    have hF : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hP : (0 : ℝ) < 2 ^ n := by positivity
    field_simp [hF.ne', hP.ne']
    <;> ring

theorem integrable_pow_gaussianReal_zero_one (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  simpa only [id_eq, zero_mul, Real.exp_zero, mul_one] using
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h n)

end

end SixVertexJams.Brownian
