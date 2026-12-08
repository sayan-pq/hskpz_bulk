import SixVertexJams.HermitianTraceCoordinates
import SixVertexJams.HermitianRadialSpectrum
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exponential moments of ordered Gaussian Hermitian eigenvalues
-/

namespace SixVertexJams.Dyson

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexConjugate NNReal

noncomputable section

theorem continuous_hermitianOfCoordinates {n : ℕ} :
    Continuous (@hermitianOfCoordinates n) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have h (k : HermitianCoordinate n) :
      Continuous (fun z : HermitianCoordinate n → ℝ => (z k : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply k)
  have hUpper (a b : Fin n) (hab : a < b) :
      Continuous (fun z => upperHemCoords z a b hab) := by
    unfold upperHemCoords
    exact ((h _).add (continuous_const.mul (h _))).div_const _
  change Continuous (fun z : HermitianCoordinate n → ℝ =>
    if h : i < j then upperHemCoords z i j h else
      if h : j < i then conj (upperHemCoords z j i h) else (z (.inl i) : ℂ))
  split_ifs
  · exact hUpper _ _ _
  · exact Complex.continuous_conj.comp (hUpper _ _ _)
  · exact h _

theorem continuous_finiteIncreasingEigenvalues {n : ℕ} :
    Continuous (@finiteIncreasingEigenvalues n) := by
  apply continuous_pi
  intro i
  exact (continuous_apply (((finCongr (Fintype.card_fin n)).symm i).rev)).comp
    continuous_sortedEigenvalues

theorem monotone_finiteIncreasingEigenvalues {n : ℕ} (A : HermitianMatrix (Fin n)) :
    Monotone (finiteIncreasingEigenvalues A) := by
  intro i j hij
  exact sortedEigenvalues_antitone A (Fin.rev_le_rev.mpr hij)

theorem norm_finiteIncreasingEigenvalues_hermitianOfCoordinates_le {n : ℕ}
    (z : HermitianCoordinate n → ℝ) :
    ‖finiteIncreasingEigenvalues (hermitianOfCoordinates z)‖ ≤ ∑ i, |z i| := by
  let S := ∑ i, |z i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSz : ∑ i, (z i) ^ 2 ≤ S ^ 2 := by
    rw [pow_two, show S * S = ∑ i, S * |z i| by exact Finset.mul_sum ..]
    apply Finset.sum_le_sum
    intro i _
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)) (abs_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hS).mpr
  intro i
  let j := ((finCongr (Fintype.card_fin n)).symm i).rev
  have hSq := sq_sortedEigenvalues_le_trace_mul_self (hermitianOfCoordinates z) j
  rw [← pow_two, trace_sq_hermitianOfCoordinates] at hSq
  have h := hSq.trans hSz
  change |sortedEigenvalues (hermitianOfCoordinates z) j| ≤ S
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hS (by rwa [sq_abs])

private theorem integrable_exp_mul_abs_gaussianReal (a c : ℝ) (v : ℝ≥0) :
    Integrable (fun z => Real.exp (c * |z|)) (gaussianReal a v) := by
  have h := (integrable_exp_mul_gaussianReal (μ := a) (v := v) c).add
    (integrable_exp_mul_gaussianReal (μ := a) (v := v) (-c))
  apply h.mono' (by fun_prop)
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_neg hz, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- The law of ordered eigenvalues of shifted, independent Gaussian
Hermitian coordinates has exponential moments of every nonnegative order. -/
theorem integrable_exp_norm_gaussianHermitianSpectrum {n : ℕ}
    (x : HermitianCoordinate n → ℝ) (v : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun y : Fin n → ℝ => Real.exp (c * ‖y‖))
      ((Measure.pi fun i => gaussianReal (x i) v).map
        (fun z => finiteIncreasingEigenvalues (hermitianOfCoordinates z))) := by
  have hm := (continuous_finiteIncreasingEigenvalues.comp
    (continuous_hermitianOfCoordinates (n := n))).measurable
  change Integrable (fun y : Fin n → ℝ => Real.exp (c * ‖y‖))
    ((Measure.pi fun i => gaussianReal (x i) v).map
      (finiteIncreasingEigenvalues ∘ hermitianOfCoordinates))
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
  have h := Integrable.fintype_prod
    (fun i : HermitianCoordinate n => integrable_exp_mul_abs_gaussianReal (x i) c v)
  apply h.mono' (by exact (Real.continuous_exp.comp (continuous_const.mul
    ((continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).norm))).aestronglyMeasurable)
  filter_upwards with z
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum, ← Finset.mul_sum]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (norm_finiteIncreasingEigenvalues_hermitianOfCoordinates_le z) hc)

end

end SixVertexJams.Dyson
