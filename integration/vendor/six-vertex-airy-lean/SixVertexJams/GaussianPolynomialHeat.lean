import SixVertexJams.GaussianPolynomialShift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact finite heat semigroup for polynomials
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def polynomialHeatSeries (p : MvPolynomial ι ℝ) (x : ι → ℝ) (t : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1),
    (t ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
      MvPolynomial.eval x ((polynomialLaplacian^[k]) p)

private theorem polynomialHeatSeries_noise_eq (p : MvPolynomial ι ℝ) (x : ι → ℝ)
    (r : ℝ) (K : ℕ) :
    polynomialHeatSeries p x (r ^ 2) K = ∑ k ∈ Finset.range (K + 1),
      (MvPolynomial.eval x ((polynomialLaplacian^[k]) p) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
        r ^ (2 * k) := by
  unfold polynomialHeatSeries
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_mul]
  ring

@[simp] theorem polynomialHeatSeries_zero_time (p : MvPolynomial ι ℝ) (x : ι → ℝ) (K : ℕ) :
    polynomialHeatSeries p x 0 K = MvPolynomial.eval x p := by
  unfold polynomialHeatSeries
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

@[simp] theorem polynomialHeatSeries_zero_cutoff (p : MvPolynomial ι ℝ) (x : ι → ℝ) (t : ℝ) :
    polynomialHeatSeries p x t 0 = MvPolynomial.eval x p := by
  simp [polynomialHeatSeries]

private theorem hasDerivAt_polynomialHeatSeries_succ (p : MvPolynomial ι ℝ) (x : ι → ℝ)
    (r : ℝ) (K : ℕ) :
    HasDerivAt (fun q => polynomialHeatSeries p x (q ^ 2) (K + 1))
      (r * polynomialHeatSeries (polynomialLaplacian p) x (r ^ 2) K) r := by
  simp_rw [polynomialHeatSeries_noise_eq]
  refine (HasDerivAt.fun_sum (fun k _ =>
    (((hasDerivAt_id' r).pow (2 * k)).const_mul
      (MvPolynomial.eval x ((polynomialLaplacian^[k]) p) /
        ((2 : ℝ) ^ k * (k.factorial : ℝ)))))).congr_deriv ?_
  simp only [mul_one]
  let f (k : ℕ) := (MvPolynomial.eval x ((polynomialLaplacian^[k]) p) /
    ((2 : ℝ) ^ k * (k.factorial : ℝ))) * ((2 * k : ℕ) * r ^ (2 * k - 1))
  change (∑ k ∈ Finset.range (K + 1 + 1), f k) = _
  rw [Finset.sum_range_succ']
  have h₀ : f 0 = 0 := by simp [f]
  rw [h₀, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change f (k + 1) = _
  have h : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  simp only [f, h, pow_succ r (2 * k), Function.iterate_succ_apply, Nat.factorial_succ, pow_succ (2 : ℝ) k,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  have hF : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have hk : 0 < (k : ℝ) + 1 := by positivity
  field_simp [hF.ne', hP.ne', hk.ne']
  <;> ring

private theorem gaussianPolynomialShift_eq_heatSeries_of_iterate_zero
    (K : ℕ) (p : MvPolynomial ι ℝ)
    (hZero : (polynomialLaplacian^[K + 1]) p = 0)
    (x : ι → ℝ) (r : ℝ) :
    gaussianPolynomialShift p x r = polynomialHeatSeries p x (r ^ 2) K := by
  induction K generalizing p r with
  | zero =>
    change polynomialLaplacian p = 0 at hZero
    have h (q : ℝ) : HasDerivAt (gaussianPolynomialShift p x) 0 q := by
      simpa only [hZero, gaussianPolynomialShift_zero, mul_zero] using
        hasDerivAt_gaussianPolynomialShift p x q
    rw [polynomialHeatSeries_zero_cutoff, ← gaussianPolynomialShift_zero_scale p x]
    exact is_const_of_deriv_eq_zero (fun q => (h q).differentiableAt) (fun q => (h q).deriv) _ _
  | succ K ih =>
    have hZ : (polynomialLaplacian^[K + 1]) (polynomialLaplacian p) = 0 := by
      exact (Function.iterate_succ_apply _ _ _).symm.trans hZero
    let f (q : ℝ) := gaussianPolynomialShift p x q - polynomialHeatSeries p x (q ^ 2) (K + 1)
    have h (q : ℝ) : HasDerivAt f 0 q := by
      have hG := hasDerivAt_gaussianPolynomialShift p x q
      rw [ih (polynomialLaplacian p) hZ q] at hG
      unfold f
      simpa only [sub_self] using! hG.sub (hasDerivAt_polynomialHeatSeries_succ p x q K)
    have h₀ : f 0 = 0 := by simp [f]
    have hF := is_const_of_deriv_eq_zero (fun q => (h q).differentiableAt) (fun q => (h q).deriv) r 0
    rw [h₀] at hF
    exact sub_eq_zero.mp hF

theorem totalDegree_polynomialLaplacian_iterate_le (p : MvPolynomial ι ℝ) (K : ℕ) :
    ((polynomialLaplacian^[K]) p).totalDegree ≤ p.totalDegree - 2 * K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    have h := totalDegree_polynomialLaplacian_le ((polynomialLaplacian^[K]) p)
    omega

theorem polynomialLaplacian_eq_zero_of_totalDegree_le_one (p : MvPolynomial ι ℝ)
    (hp : p.totalDegree ≤ 1) : polynomialLaplacian p = 0 := by
  rw [polynomialLaplacian_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h := totalDegree_pderiv_le p i
  have h₀ : (pderiv i p).totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h₀, pderiv_C]

/-- The matrix and scalar coordinate Gaussian heat semigroups are finite
polynomial expansions, with the same Euclidean Laplacian normalization. -/
theorem gaussianPolynomialShift_sqrt_eq_polynomialHeatSeries (p : MvPolynomial ι ℝ)
    (x : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) (K : ℕ) (hK : p.totalDegree ≤ 2 * K + 1) :
    gaussianPolynomialShift p x (Real.sqrt t) = polynomialHeatSeries p x t K := by
  have hZero : (polynomialLaplacian^[K + 1]) p = 0 := by
    rw [Function.iterate_succ_apply']
    apply polynomialLaplacian_eq_zero_of_totalDegree_le_one
    have h := totalDegree_polynomialLaplacian_iterate_le p K
    omega
  simpa only [Real.sq_sqrt ht] using
    gaussianPolynomialShift_eq_heatSeries_of_iterate_zero K p hZero x (Real.sqrt t)

end

end SixVertexJams.Brownian
