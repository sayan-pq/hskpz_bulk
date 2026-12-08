import SixVertexJams.ReferenceKernelSystem
import SixVertexJams.PolynomialProjections

/-!
# Projections for a reference kernel system

The common degree-truncated polynomial space of Lemma 3.6 applies to
every regime once the reference recurrence identifies its orthogonal
polynomial family.
-/

open MeasureTheory ProbabilityTheory Set Polynomial Filter SixVertexJams.ProjectionComparison
open scoped BigOperators Polynomial

namespace SixVertexJams.Spectral.Reference.KernelSystem

noncomputable section

variable {P : Parameters} (K : KernelSystem P)

/-- Squared norm of the monic reference polynomial, represented as a real number. -/
def realNorm (n : ℕ) : ℝ :=
  ∫ x : ℝ, (K.polynomial n).eval x ^ 2 ∂referenceMeasure P

theorem realNorm_cast (n : ℕ) : (K.realNorm n : ℂ) = K.norm n :=
  K.polynomial_sqNorm n

theorem realNorm_pos (n : ℕ) : 0 < K.realNorm n := by
  have hp : 0 ≤ K.realNorm n := integral_nonneg (fun _ => sq_nonneg _)
  have hn : K.realNorm n ≠ 0 := by
    intro hz
    have h := K.realNorm_cast n
    rw [hz, Complex.ofReal_zero] at h
    exact K.norm_ne_zero n h.symm
  exact lt_of_le_of_ne hp hn.symm

theorem realNorm_eq_scale_sq (n : ℕ) :
    K.realNorm n = ‖K.scale n‖ ^ 2 * (K.kernel n 0).re := by
  have hs : K.scale n = (((n.factorial : ℝ) * K.phiSlope ^ n : ℝ) : ℂ) := by
    unfold scale
    push_cast
    rfl
  have h := congrArg Complex.re (K.realNorm_cast n)
  rw [Complex.ofReal_re, norm, hs, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at h
  rw [h, hs, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Real tilt of the monic reference polynomial transform. -/
def realLaplace (n : ℕ) (ξ : ℝ) : ℝ :=
  realPolynomialLaplace P (K.polynomial n) ξ

theorem realLaplace_cast (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    (K.realLaplace n ξ : ℂ) = K.laplace n (ξ : ℂ) :=
  (realPolynomialLaplace_cast P _ ξ).trans (K.polynomialLaplace_eq n hξ)

theorem abs_realLaplace (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    |K.realLaplace n ξ| = ‖K.scale n‖ * ‖K.phi (ξ : ℂ)‖ ^ n * ‖K.kernel n (ξ : ℂ)‖ := by
  have h := congrArg Norm.norm (K.realLaplace_cast n hξ)
  simpa only [KernelSystem.laplace, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow] using h

theorem realLaplace_ne_zero (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hPhi : K.phi (ξ : ℂ) ≠ 0) (hK : K.kernel n (ξ : ℂ) ≠ 0) :
    K.realLaplace n ξ ≠ 0 := by
  intro hz
  have h := K.realLaplace_cast n hξ
  rw [hz, Complex.ofReal_zero] at h
  exact (mul_ne_zero (mul_ne_zero (K.scale_ne_zero n) (pow_ne_zero n hPhi)) hK) h.symm

/-- Exponential remainder against the reference polynomial basis. -/
def exponentialRemainder (n : ℕ) (ξ x : ℝ) : ℝ :=
  Real.exp (ξ * x) -
    ∑ j ∈ Finset.range n, (K.realLaplace j ξ / K.realNorm j) * (K.polynomial j).eval x

/-- The two discrepancy energies in (3.10), with an explicit common error rate. -/
def EnergyBounds (S : Set ℝ) (rate : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → (
    let p := fun x : ℝ => (K.polynomial n).eval x
    PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) p p ∧
      errorEnergy (baseMeasure P) (density P) (referenceDensity P) p ≤ rate n * K.realNorm n) ∧
  ∀ ξ ∈ insert 0 S, (
    let e := K.exponentialRemainder n ξ
    PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) e e ∧
      errorEnergy (baseMeasure P) (density P) (referenceDensity P) e ≤ rate n * ‖K.phi (ξ : ℂ)‖ ^ (2 * n))

private theorem pairing (i j : ℕ) :
    weightedPair (baseMeasure P) (referenceDensity P) (evaluationMap (K.polynomial i))
      (evaluationMap (K.polynomial j)) = if i = j then K.realNorm i else 0 := by
  rw [weightedPair_referenceMeasure]
  simp only [evaluationMap_apply]
  rcases lt_trichotomy i j with hLT | rfl | hGT
  · rw [if_neg hLT.ne]
    apply K.polynomial_orthogonal
    rw [(K.polynomial_natDegree_monic i).1]
    exact hLT
  · simp [realNorm, pow_two]
  · rw [if_neg hGT.ne']
    simp_rw [mul_comm ((K.polynomial i).eval _)]
    apply K.polynomial_orthogonal
    rw [(K.polynomial_natDegree_monic j).1]
    exact hGT

def powerProjection (n : ℕ) :
    Projection (baseMeasure P) (referenceDensity P) (polynomialSpace n) (fun x => x ^ n) :=
  monicPowerProjection (baseMeasure P) (referenceDensity P) n (K.polynomial n)
    (K.polynomial_natDegree_monic n).1 (K.polynomial_natDegree_monic n).2 (by
      intro p hp
      rw [weightedPair_referenceMeasure]
      simp only [evaluationMap_apply, mul_comm ((K.polynomial n).eval _)]
      exact K.polynomial_orthogonal n p hp)

theorem powerProjection_residual (n : ℕ) :
    (K.powerProjection n).residual = evaluationMap (K.polynomial n) :=
  monicPowerProjection_residual _ _ _ _ _ _ _

def exponentialProjection (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Projection (baseMeasure P) (referenceDensity P) (polynomialSpace n) (fun x => Real.exp (ξ * x)) :=
  monicFamilyProjection (baseMeasure P) (referenceDensity P) (fun x => Real.exp (ξ * x))
    K.polynomial (fun j => (K.polynomial_natDegree_monic j).1)
    (fun j => (K.polynomial_natDegree_monic j).2) n
    (fun i j => (pairIntegrable_referenceMeasure P _ _).mpr (integrable_eval_pair_of_zero
      (mem_interior_integrableExpSet_referenceMeasure P (zero_mem_real_strip P)) _ _))
    (fun i => (pairIntegrable_referenceMeasure P _ _).mpr (by
      simpa only [evaluationMap_apply, mul_comm] using integrable_eval_mul_exp
        (mem_interior_integrableExpSet_referenceMeasure P hξ) (K.polynomial i)))
    (fun {i j} hij => (K.pairing i j).trans (if_neg (fun heq => hij (Fin.ext heq))))
    (fun i => (K.pairing i i).trans (if_pos rfl) ▸ (K.realNorm_pos i).ne')

theorem exponentialProjection_component (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (x : ℝ) :
    (K.exponentialProjection n hξ).component x =
      ∑ j ∈ Finset.range n, (K.realLaplace j ξ / K.realNorm j) * (K.polynomial j).eval x := by
  unfold exponentialProjection
  rw [monicFamilyProjection_component (n := n) (hOrth := fun {i j} hij =>
    (K.pairing i j).trans (if_neg (fun heq => hij (Fin.ext heq))))]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [K.pairing, if_pos rfl, weightedPair_referenceMeasure]
  simp only [evaluationMap_apply, realLaplace, realPolynomialLaplace, mul_comm (Real.exp _)]

theorem exponentialProjection_residual (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    (K.exponentialProjection n hξ).residual = K.exponentialRemainder n ξ := by
  funext x
  simp only [Projection.residual, Pi.sub_apply, K.exponentialProjection_component n hξ,
    exponentialRemainder]

theorem exponentialProjection_pair_components (n : ℕ) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    weightedPair (baseMeasure P) (referenceDensity P)
      (K.exponentialProjection n hξ).component (K.exponentialProjection n hζ).component =
      ∑ j ∈ Finset.range n, K.realLaplace j ξ * K.realLaplace j ζ / K.realNorm j := by
  apply component_pair_of_exponential_formula _ _ (polynomialSpace_momentSpace P n).pairs_ref
    (polynomialSpace_exp_input P n hξ).pairs_ref K.polynomial
    (fun j => (K.polynomial_natDegree_monic j).1) (fun j => (K.polynomial_natDegree_monic j).2)
    (fun j => K.realLaplace j ξ) (fun j => K.realLaplace j ζ) K.realNorm
  · intro j hj
    rw [weightedPair_referenceMeasure]
    simp only [evaluationMap_apply, realLaplace, realPolynomialLaplace, mul_comm (Real.exp _)]
  · exact K.exponentialProjection_component n hζ

end

end SixVertexJams.Spectral.Reference.KernelSystem
