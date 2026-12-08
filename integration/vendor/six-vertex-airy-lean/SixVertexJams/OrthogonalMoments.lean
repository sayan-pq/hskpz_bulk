import SixVertexJams.MomentMeasure
import SixVertexJams.FramedHankel
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Monic orthogonal polynomials for the moment measure

The Gram matrix is positive definite because a nonzero polynomial cannot
vanish almost everywhere on the continuous measure or on the even lattice.
The lower coefficients of each monic polynomial solve its finite moment
orthogonality equations.
-/

namespace SixVertexJams.FramedHankel

open Set MeasureTheory Matrix Polynomial
open scoped BigOperators ENNReal Matrix

noncomputable section

private theorem zero_mem_spectralStrip (P : Spectral.Parameters) :
    (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨neg_lt_zero.mpr P.gammaPlus_pos, P.gammaMinus_pos⟩

theorem integrable_power_momentMeasure (P : Spectral.Parameters) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (Spectral.momentMeasure P) := by
  simpa using Spectral.integrable_pow_mul_exp_momentMeasure P (zero_mem_spectralStrip P) n

theorem integrable_power_product (P : Spectral.Parameters) (i j : ℕ) :
    Integrable (fun x : ℝ => x ^ i * x ^ j) (Spectral.momentMeasure P) := by
  simpa only [pow_add] using integrable_power_momentMeasure P (i + j)

private theorem eq_zero_of_ae_eval_eq_zero (P : Spectral.Parameters) (p : ℝ[X])
    (h : (fun x => p.eval x) =ᵐ[Spectral.momentMeasure P] 0) : p = 0 := by
  have hBase : ∀ᵐ x ∂Spectral.baseMeasure P, p.eval x = 0 := by
    have hImp := (ae_withDensity_iff (Spectral.Reference.measurable_density P).ennreal_ofReal
      (p := fun x => p.eval x = 0)).mp h
    exact hImp.mono fun x hx => hx (ENNReal.ofReal_ne_zero_iff.mpr
      (Spectral.Reference.density_pos P x))
  by_cases hAF : P.regime = .antiferroelectric
  · rw [Spectral.baseMeasure, if_pos hAF, Measure.ae_ennreal_smul_measure_iff (by norm_num)] at hBase
    have hMeas : MeasurableSet {x | p.eval x = 0} :=
      p.continuous.measurable (measurableSet_singleton 0)
    rw [ae_map_iff Spectral.measurable_evenSite.aemeasurable hMeas, Measure.ae_count_iff] at hBase
    by_contra hp
    have hInj : Function.Injective Spectral.evenSite := by
      intro a b hab
      unfold Spectral.evenSite at hab
      exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
    exact (infinite_range_of_injective hInj) ((finite_setOf_isRoot hp).subset
      (by rintro _ ⟨j, rfl⟩; exact hBase j))
  · rw [Spectral.baseMeasure, if_neg hAF] at hBase
    apply Polynomial.funext
    intro x
    simpa only [eval_zero] using congrFun
      (Measure.eq_of_ae_eq hBase p.continuous continuous_const) x

private def polynomialOfWeights {n : ℕ} (v : Fin n → ℝ) : ℝ[X] :=
  ∑ i, monomial i.val (v i)

private theorem polynomialOfWeights_eval {n : ℕ} (v : Fin n → ℝ) (x : ℝ) :
    (polynomialOfWeights v).eval x = ∑ i, v i * x ^ i.val := by
  simp only [polynomialOfWeights, eval_finsetSum, eval_monomial]

private theorem polynomialOfWeights_coeff {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (polynomialOfWeights v).coeff i.val = v i := by
  simp [polynomialOfWeights, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj]

private theorem polynomialOfWeights_coeff_large {n : ℕ} (v : Fin n → ℝ) (i : ℕ)
    (hi : n ≤ i) : (polynomialOfWeights v).coeff i = 0 := by
  simp only [polynomialOfWeights, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  exact Finset.sum_eq_zero fun j _ => if_neg (ne_of_lt (j.isLt.trans_le hi))

private theorem quadratic_gram_eq_integral (P : Spectral.Parameters) {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ (gram (Spectral.momentMeasure P) n *ᵥ v) =
      ∫ x, (polynomialOfWeights v).eval x ^ 2 ∂Spectral.momentMeasure P := by
  let μ := Spectral.momentMeasure P
  let f (i j : Fin n) (x : ℝ) := (v i * v j) * (x ^ i.val * x ^ j.val)
  have hInt (i j : Fin n) : Integrable (f i j) μ :=
    (integrable_power_product P i.val j.val).const_mul _
  calc
    _ = ∑ i, ∑ j, ∫ x, f i j x ∂μ := by
      simp only [dotProduct, mulVec, gram, f, integral_const_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∫ x, ∑ i, ∑ j, f i j x ∂μ := by
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hInt i j))]
      exact Finset.sum_congr rfl fun i _ =>
        (integral_finsetSum Finset.univ (fun j _ => hInt i j)).symm
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      simp only [polynomialOfWeights_eval, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      ring

private theorem integral_polynomial_square_pos (P : Spectral.Parameters) (p : ℝ[X])
    (hp : p ≠ 0) (hInt : Integrable (fun x => p.eval x ^ 2) (Spectral.momentMeasure P)) :
    0 < ∫ x, p.eval x ^ 2 ∂Spectral.momentMeasure P := by
  have hNonnegative : 0 ≤ (fun x : ℝ => p.eval x ^ 2) := fun x => sq_nonneg _
  refine (integral_nonneg hNonnegative).lt_of_ne' ?_
  intro h
  apply hp
  apply eq_zero_of_ae_eval_eq_zero P p
  filter_upwards [(integral_eq_zero_iff_of_nonneg hNonnegative hInt).mp h] with x hx
  simpa only [Pi.zero_apply, pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)] using hx

private theorem polynomialOfWeights_square_integrable (P : Spectral.Parameters) {n : ℕ}
    (v : Fin n → ℝ) :
    Integrable (fun x => (polynomialOfWeights v).eval x ^ 2) (Spectral.momentMeasure P) := by
  simp only [polynomialOfWeights_eval, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    ((integrable_power_product P i.val j.val).const_mul (v i * v j)).congr
      (.of_forall fun x => by ring)

theorem gram_posDef_momentMeasure (P : Spectral.Parameters) (n : ℕ) :
    (gram (Spectral.momentMeasure P) n).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change star (gram (Spectral.momentMeasure P) n j i) =
      gram (Spectral.momentMeasure P) n i j
    simp [gram, mul_comm]
  · intro v hv
    change 0 < v ⬝ᵥ (gram (Spectral.momentMeasure P) n *ᵥ v)
    rw [quadratic_gram_eq_integral]
    refine integral_polynomial_square_pos P _ ?_ (polynomialOfWeights_square_integrable P v)
    intro h
    apply hv
    funext i
    rw [← polynomialOfWeights_coeff v i, h, coeff_zero, Pi.zero_apply]

/-- The lower coefficients of the degree-`n` monic orthogonal polynomial. -/
def lowerCoefficients (P : Spectral.Parameters) (n : ℕ) : Fin n → ℝ :=
  -(gram (Spectral.momentMeasure P) n)⁻¹ *ᵥ
    (fun i => ∫ x, x ^ i.val * x ^ n ∂Spectral.momentMeasure P)

/-- The degree-`n` monic polynomial orthogonal to all smaller degrees. -/
def monicOrthogonal (P : Spectral.Parameters) (n : ℕ) : ℝ[X] :=
  X ^ n + polynomialOfWeights (lowerCoefficients P n)

theorem monicOrthogonal_coeff_degree (P : Spectral.Parameters) (n : ℕ) :
    (monicOrthogonal P n).coeff n = 1 := by
  simp [monicOrthogonal, polynomialOfWeights_coeff_large]

theorem monicOrthogonal_coeff_above_degree (P : Spectral.Parameters) {n k : ℕ} (hk : n < k) :
    (monicOrthogonal P n).coeff k = 0 := by
  simp [monicOrthogonal, coeff_X_pow, hk.ne', polynomialOfWeights_coeff_large _ _ hk.le]

theorem monicOrthogonal_natDegree (P : Spectral.Parameters) (n : ℕ) :
    (monicOrthogonal P n).natDegree = n := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ h =>
    monicOrthogonal_coeff_above_degree P h) (le_natDegree_of_ne_zero ?_)
  rw [monicOrthogonal_coeff_degree]
  exact one_ne_zero

theorem monicOrthogonal_monic (P : Spectral.Parameters) (n : ℕ) :
    (monicOrthogonal P n).Monic := by
  change (monicOrthogonal P n).coeff (monicOrthogonal P n).natDegree = 1
  rw [monicOrthogonal_natDegree, monicOrthogonal_coeff_degree]

private theorem eval_eq_sum_fin {p : ℝ[X]} {n : ℕ} (hp : p.natDegree < n) (x : ℝ) :
    p.eval x = ∑ i : Fin n, p.coeff i.val * x ^ i.val := by
  rw [eval_eq_sum_range' hp]
  exact (Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i) n).symm

theorem integrable_eval_momentMeasure (P : Spectral.Parameters) (p : ℝ[X]) :
    Integrable (fun x => p.eval x) (Spectral.momentMeasure P) := by
  simp_rw [eval_eq_sum_fin (Nat.lt_succ_self p.natDegree)]
  exact integrable_finsetSum Finset.univ fun i _ =>
    (integrable_power_momentMeasure P i.val).const_mul _

theorem integrable_eval_mul_momentMeasure (P : Spectral.Parameters) (p q : ℝ[X]) :
    Integrable (fun x => p.eval x * q.eval x) (Spectral.momentMeasure P) := by
  simpa only [eval_mul] using integrable_eval_momentMeasure P (p * q)

private theorem integral_monicOrthogonal_mul_power_zero (P : Spectral.Parameters) {n : ℕ}
    (j : Fin n) :
    (∫ x, x ^ j.val * (monicOrthogonal P n).eval x ∂Spectral.momentMeasure P) = 0 := by
  let μ := Spectral.momentMeasure P
  let G := gram μ n
  let v : Fin n → ℝ := fun i => ∫ x, x ^ i.val * x ^ n ∂μ
  have hUnit := isUnit_iff_ne_zero.mpr (gram_posDef_momentMeasure P n).det_pos.ne'
  have hSolve : G *ᵥ lowerCoefficients P n = -v := by
    change G *ᵥ ((-G⁻¹) *ᵥ v) = -v
    rw [Matrix.mulVec_mulVec, Matrix.mul_neg, Matrix.mul_nonsing_inv _ hUnit,
      Matrix.neg_mulVec, Matrix.one_mulVec]
  have hInt (i : Fin n) : Integrable (fun x : ℝ =>
      x ^ j.val * (lowerCoefficients P n i * x ^ i.val)) μ :=
    ((integrable_power_product P j.val i.val).const_mul _).congr
      (.of_forall fun x => by ring)
  simp only [monicOrthogonal, eval_add, eval_pow, eval_X, polynomialOfWeights_eval,
    mul_add, Finset.mul_sum]
  rw [integral_add (integrable_power_product P j.val n)
    (integrable_finsetSum Finset.univ fun i _ => hInt i),
    integral_finsetSum Finset.univ fun i _ => hInt i]
  have hEq (i : Fin n) :
      (∫ x, x ^ j.val * (lowerCoefficients P n i * x ^ i.val) ∂μ) =
        G j i * lowerCoefficients P n i := by
    rw [show (fun x : ℝ => x ^ j.val * (lowerCoefficients P n i * x ^ i.val)) =
        (fun x : ℝ => (x ^ j.val * x ^ i.val) * lowerCoefficients P n i) by
          funext x; ring]
    exact integral_mul_const _ _
  simp only [hEq]
  change v j + (G *ᵥ lowerCoefficients P n) j = 0
  rw [hSolve, Pi.neg_apply, add_neg_cancel]

/-- Orthogonality to all polynomials of smaller degree. -/
theorem integral_eval_mul_monicOrthogonal_eq_zero (P : Spectral.Parameters) {n : ℕ}
    (p : ℝ[X]) (hDegree : p.natDegree < n) :
    (∫ x, p.eval x * (monicOrthogonal P n).eval x ∂Spectral.momentMeasure P) = 0 := by
  let μ := Spectral.momentMeasure P
  let q := monicOrthogonal P n
  have hInt (i : Fin n) : Integrable (fun x => x ^ i.val * q.eval x) μ := by
    simpa only [eval_pow, eval_X] using integrable_eval_mul_momentMeasure P (X ^ i.val) q
  simp_rw [eval_eq_sum_fin hDegree, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ (fun i _ => (hInt i).const_mul _)]
  simp only [integral_const_mul]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_monicOrthogonal_mul_power_zero, mul_zero]

/-- The squared norm (h_n) of the monic polynomial. -/
def monicOrthogonalNorm (P : Spectral.Parameters) (n : ℕ) : ℝ :=
  ∫ x, (monicOrthogonal P n).eval x ^ 2 ∂Spectral.momentMeasure P

theorem monicOrthogonalNorm_pos (P : Spectral.Parameters) (n : ℕ) :
    0 < monicOrthogonalNorm P n := by
  refine integral_polynomial_square_pos P _ (monicOrthogonal_monic P n).ne_zero ?_
  simpa only [pow_two] using
    integrable_eval_mul_momentMeasure P (monicOrthogonal P n) (monicOrthogonal P n)

theorem monicOrthogonal_pairing (P : Spectral.Parameters) (i j : ℕ) :
    (∫ x, (monicOrthogonal P i).eval x * (monicOrthogonal P j).eval x
      ∂Spectral.momentMeasure P) = if i = j then monicOrthogonalNorm P i else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [if_neg hij.ne]
    exact integral_eval_mul_monicOrthogonal_eq_zero P _ (by simpa [monicOrthogonal_natDegree] using hij)
  · simp [monicOrthogonalNorm, pow_two]
  · rw [if_neg hji.ne']
    calc
      _ = ∫ x, (monicOrthogonal P j).eval x * (monicOrthogonal P i).eval x
          ∂Spectral.momentMeasure P := by
        exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
      _ = 0 := integral_eval_mul_monicOrthogonal_eq_zero P _
        (by simpa [monicOrthogonal_natDegree] using hji)

/-- Coefficients of the first (n) monic orthogonal polynomials. -/
def orthogonalCoefficients (P : Spectral.Parameters) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (monicOrthogonal P i.val).coeff j.val

theorem orthogonalCoefficients_det (P : Spectral.Parameters) (n : ℕ) :
    (orthogonalCoefficients P n).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · exact Finset.prod_eq_one fun i _ => monicOrthogonal_coeff_degree P i.val
  · intro i j hij
    exact monicOrthogonal_coeff_above_degree P (OrderDual.toDual_lt_toDual.mp hij)

def orthogonalCoefficients_invertible (P : Spectral.Parameters) (n : ℕ) :
    Invertible (orthogonalCoefficients P n) :=
  letI : Invertible (orthogonalCoefficients P n).det :=
    invertibleOfNonzero (by rw [orthogonalCoefficients_det]; exact one_ne_zero)
  Matrix.invertibleOfDetInvertible _

theorem basisEval_orthogonalCoefficients (P : Spectral.Parameters) (n : ℕ) (j : Fin n) (x : ℝ) :
    basisEval (orthogonalCoefficients P n) j x = (monicOrthogonal P j.val).eval x := by
  symm
  exact eval_eq_sum_fin (by rw [monicOrthogonal_natDegree]; exact j.isLt) x

theorem orthogonalCoefficients_orthogonality (P : Spectral.Parameters) (n : ℕ) (i j : Fin n) :
    (∫ x, basisEval (orthogonalCoefficients P n) i x * basisEval (orthogonalCoefficients P n) j x
      ∂Spectral.momentMeasure P) = if i = j then monicOrthogonalNorm P i.val else 0 := by
  simp only [basisEval_orthogonalCoefficients, monicOrthogonal_pairing, Fin.val_inj]

theorem orthogonalCoefficients_last_column (P : Spectral.Parameters) (n : ℕ) (j : Fin (n + 1)) :
    orthogonalCoefficients P (n + 1) j (Fin.last n) =
      if j = Fin.last n then 1 else 0 := by
  by_cases hj : j = Fin.last n
  · subst j
    exact (if_pos rfl).symm ▸ monicOrthogonal_coeff_degree P n
  · rw [if_neg hj]
    apply monicOrthogonal_coeff_above_degree P
    have hLe := j.isLt
    have hNe : j.val ≠ n := fun h => hj (Fin.ext h)
    change j.val < n
    omega

end

end SixVertexJams.FramedHankel
