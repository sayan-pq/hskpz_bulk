import SixVertexJams.GaussianPolynomialMoments
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Nat.Choose.Sum

/-!
# Heat evolution of affine Gaussian moments
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

noncomputable section

def shiftedNormalMoment (n : ℕ) (x r : ℝ) : ℝ :=
  ∫ z, (x + r * z) ^ n ∂gaussianReal 0 1

private theorem affine_pow_eq_sum (n : ℕ) (x r : ℝ) :
    (fun z : ℝ => (x + r * z) ^ n) =
      fun z => ∑ k ∈ Finset.range (n + 1),
        (x ^ (n - k) * (n.choose k : ℝ) * r ^ k) * z ^ k := by
  funext z
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow]
  ring

theorem integrable_shiftedNormalMoment (n : ℕ) (x r : ℝ) :
    Integrable (fun z : ℝ => (x + r * z) ^ n) (gaussianReal 0 1) := by
  rw [affine_pow_eq_sum]
  exact integrable_finsetSum _ fun k _ => (integrable_pow_gaussianReal_zero_one k).const_mul _

theorem shiftedNormalMoment_eq_sum (n : ℕ) (x r : ℝ) :
    shiftedNormalMoment n x r = ∑ k ∈ Finset.range (n + 1),
      (x ^ (n - k) * (n.choose k : ℝ) * gaussianMoment k) * r ^ k := by
  rw [shiftedNormalMoment, affine_pow_eq_sum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, ← gaussianMoment]
    ring
  · intro k _
    exact (integrable_pow_gaussianReal_zero_one k).const_mul _

@[simp] theorem shiftedNormalMoment_zero_degree (x r : ℝ) :
    shiftedNormalMoment 0 x r = 1 := by simp [shiftedNormalMoment]

@[simp] theorem shiftedNormalMoment_one_degree (x r : ℝ) :
    shiftedNormalMoment 1 x r = x := by
  rw [shiftedNormalMoment_eq_sum]
  simp [Finset.sum_range_succ]

@[simp] theorem shiftedNormalMoment_zero_scale (n : ℕ) (x : ℝ) :
    shiftedNormalMoment n x 0 = x ^ n := by simp [shiftedNormalMoment]

private theorem shiftedDerivativeTerm_successor (n k : ℕ) :
    (((n + 2).choose (k + 2) : ℝ) * (k + 2 : ℕ)) * gaussianMoment (k + 2) =
      (((n + 2 : ℕ) : ℝ) * (n + 1 : ℕ)) * (n.choose k : ℝ) * gaussianMoment k := by
  have h₁ : ((n + 2).choose (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ) =
      (n + 2 : ℕ) * ((n + 1).choose (k + 1) : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (n + 1) (k + 1)).symm
  have h₂ : ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (n + 1 : ℕ) * (n.choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  rw [h₁, gaussianMoment_recurrence, ← mul_assoc,
    mul_assoc ((n + 2 : ℕ) : ℝ), h₂]
  ring

/-- The derivative in the Gaussian noise scale is the one-dimensional
heat equation with time equal to the square of that scale. -/
theorem hasDerivAt_shiftedNormalMoment (n : ℕ) (x r : ℝ) :
    HasDerivAt (shiftedNormalMoment n x)
      (r * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * shiftedNormalMoment (n - 2) x r) r := by
  cases n with
  | zero =>
    rw [show shiftedNormalMoment 0 x = fun _ => (1 : ℝ) from funext (shiftedNormalMoment_zero_degree x)]
    simpa using (hasDerivAt_const r (1 : ℝ))
  | succ n =>
    cases n with
    | zero =>
      rw [show shiftedNormalMoment 1 x = fun _ => x from funext (shiftedNormalMoment_one_degree x)]
      simpa using (hasDerivAt_const r x)
    | succ n =>
      have hEq : shiftedNormalMoment (n + 2) x =
          fun r => ∑ k ∈ Finset.range (n + 2 + 1),
            (x ^ (n + 2 - k) * ((n + 2).choose k : ℝ) * gaussianMoment k) * r ^ k :=
        funext (shiftedNormalMoment_eq_sum (n + 2) x)
      change HasDerivAt (shiftedNormalMoment (n + 2) x)
        (r * ((n + 2 : ℕ) : ℝ) * ((n + 2 - 1 : ℕ) : ℝ) *
          shiftedNormalMoment (n + 2 - 2) x r) r
      rw [hEq, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
        shiftedNormalMoment_eq_sum]
      refine (HasDerivAt.fun_sum (fun k _ =>
        (((hasDerivAt_id' r).pow k).const_mul
          (x ^ (n + 2 - k) * ((n + 2).choose k : ℝ) * gaussianMoment k)))).congr_deriv ?_
      simp only [mul_one]
      let f (k : ℕ) := x ^ (n + 2 - k) * ((n + 2).choose k : ℝ) * gaussianMoment k *
        ((k : ℝ) * r ^ (k - 1))
      change (∑ k ∈ Finset.range (n + 2 + 1), f k) = _
      rw [Finset.sum_range_succ']
      have hf₀ : f 0 = 0 := by simp [f]
      rw [hf₀, add_zero, Finset.sum_range_succ']
      have hf₁ : f 1 = 0 := by simp [f]
      rw [hf₁, add_zero]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change f (k + 1 + 1) = _
      have hT : n + 2 - (k + 1 + 1) = n - k := by omega
      have hT' : k + 1 + 1 - 1 = k + 1 := by omega
      simp only [f, hT, hT', pow_succ]
      have h := shiftedDerivativeTerm_successor n k
      rw [show k + 1 + 1 = k + 2 by omega]
      linear_combination h * (x ^ (n - k) * r ^ k * r)

end

end SixVertexJams.Brownian
