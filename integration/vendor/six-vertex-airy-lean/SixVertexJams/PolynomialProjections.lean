import SixVertexJams.ReferenceTransfer
import SixVertexJams.OrthogonalMoments
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial projections for the two moment measures

The common test space is the evaluation image of polynomials of degree
less than `n`. This identifies the abstract comparison of Lemma 3.6
with the actual monic orthogonal polynomial families.
-/

open MeasureTheory ProbabilityTheory Set Polynomial SixVertexJams.ProjectionComparison
open scoped BigOperators Polynomial ENNReal

namespace SixVertexJams.Spectral

noncomputable section

def evaluationMap : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) :=
  LinearMap.pi fun x => Polynomial.leval x

@[simp] theorem evaluationMap_apply (q : ℝ[X]) (x : ℝ) :
    evaluationMap q x = q.eval x := rfl

/-- Test functions obtained by evaluating polynomials of degree strictly below `n`. -/
def polynomialSpace (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  (degreeLT ℝ n).map evaluationMap

theorem polynomialSpace_eq_span_monic (p : ℕ → ℝ[X])
    (hDegree : ∀ j, (p j).natDegree = j) (hMonic : ∀ j, (p j).Monic) (n : ℕ) :
    polynomialSpace n = Submodule.span ℝ (Set.range (fun j : Fin n => evaluationMap (p j))) := by
  let S := Submodule.span ℝ (Set.range (fun j : Fin n => evaluationMap (p j)))
  have hpDeg (j : ℕ) : (p j).degree = ↑j := by
    rw [degree_eq_natDegree (hMonic j).ne_zero, hDegree j]
  refine le_antisymm ?_ ?_
  · have hSpan (k : ℕ) : ∀ q : ℝ[X], q.natDegree = k → q.degree < ↑n → evaluationMap q ∈ S := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro q hq hqn
        by_cases hZero : q = 0
        · simp [hZero]
        have hQDeg : q.degree = ↑k := by
          rw [degree_eq_natDegree hZero, hq]
        have hkn : k < n := by exact_mod_cast hQDeg ▸ hqn
        let a := q.leadingCoeff
        let m := C a * p k
        have ha : IsUnit a := isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hZero)
        have hmDeg : m.degree = ↑k := by
          rw [show m = C a * p k from rfl, degree_C_mul_of_isUnit ha, hpDeg]
        have hmLead : m.leadingCoeff = a := by
          rw [show m = C a * p k from rfl, leadingCoeff_C_mul_of_isUnit ha, (hMonic k).leadingCoeff,
            mul_one]
        have hmS : evaluationMap m ∈ S := by
          have hPk : evaluationMap (p k) ∈ S :=
            Submodule.subset_span ⟨(⟨k, hkn⟩ : Fin n), rfl⟩
          rw [show m = a • p k from (Polynomial.smul_eq_C_mul (p := p k) a).symm, map_smul]
          exact S.smul_mem _ hPk
        let d := q - m
        have hd : d.degree < ↑k := by
          have h := degree_sub_lt (hQDeg.trans hmDeg.symm) hZero (hmLead.symm)
          rwa [hQDeg] at h
        have hdS : evaluationMap d ∈ S := by
          by_cases hd0 : d = 0
          · simp [hd0]
          · have hDk : d.natDegree < k := (natDegree_lt_iff_degree_lt hd0).mpr hd
            exact ih _ hDk d rfl (hd.trans (by exact_mod_cast hkn))
        rw [show q = d + m by unfold d; ring, map_add]
        exact S.add_mem hdS hmS
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hf
    exact hSpan q.natDegree q rfl (mem_degreeLT.mp hq)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine Submodule.mem_map.mpr ⟨p j, mem_degreeLT.mpr ?_, rfl⟩
    rw [hpDeg]
    exact_mod_cast j.isLt

/-- Polynomial evaluation times a real tilt, with no assumption on finiteness
of the measure beyond the open exponential moment interval. -/
theorem integrable_eval_mul_exp {μ : Measure ℝ} {ξ : ℝ}
    (hξ : ξ ∈ interior (integrableExpSet id μ)) (q : ℝ[X]) :
    Integrable (fun x : ℝ => q.eval x * Real.exp (ξ * x)) μ := by
  simp_rw [eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hξ i).const_mul _

private theorem integrable_eval_of_zero {μ : Measure ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (q : ℝ[X]) :
    Integrable (evaluationMap q) μ := by
  change Integrable (fun x : ℝ => q.eval x) μ
  simpa only [zero_mul, Real.exp_zero, mul_one] using integrable_eval_mul_exp h0 q

theorem integrable_eval_pair_of_zero {μ : Measure ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (p q : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x * q.eval x) μ := by
  have h := integrable_eval_of_zero h0 (p * q)
  change Integrable (fun x : ℝ => (p * q).eval x) μ at h
  simpa only [eval_mul] using h

theorem weightedPair_momentMeasure (P : Parameters) (f g : ℝ → ℝ) :
    weightedPair (baseMeasure P) (Reference.density P) f g =
      ∫ x : ℝ, f x * g x ∂momentMeasure P :=
  weightedPair_eq_integral_withDensity (Reference.measurable_density P)
    (fun x => (Reference.density_pos P x).le) f g

theorem weightedPair_referenceMeasure (P : Parameters) (f g : ℝ → ℝ) :
    weightedPair (baseMeasure P) (Reference.referenceDensity P) f g =
      ∫ x : ℝ, f x * g x ∂Reference.referenceMeasure P :=
  weightedPair_eq_integral_withDensity (Reference.measurable_referenceDensity P)
    (fun x => (Reference.referenceDensity_pos P x).le) f g

theorem pairIntegrable_momentMeasure (P : Parameters) (f g : ℝ → ℝ) :
    PairIntegrable (baseMeasure P) (Reference.density P) f g ↔
      Integrable (fun x : ℝ => f x * g x) (momentMeasure P) :=
  pairIntegrable_iff_withDensity (Reference.measurable_density P)
    (fun x => (Reference.density_pos P x).le) f g

theorem pairIntegrable_referenceMeasure (P : Parameters) (f g : ℝ → ℝ) :
    PairIntegrable (baseMeasure P) (Reference.referenceDensity P) f g ↔
      Integrable (fun x : ℝ => f x * g x) (Reference.referenceMeasure P) :=
  pairIntegrable_iff_withDensity (Reference.measurable_referenceDensity P)
    (fun x => (Reference.referenceDensity_pos P x).le) f g

theorem zero_mem_real_strip (P : Parameters) :
    (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩

theorem polynomialSpace_momentSpace (P : Parameters) (n : ℕ) :
    MomentSpace (baseMeasure P) (Reference.density P) (Reference.referenceDensity P)
      (polynomialSpace n) where
  measurable := by
    rintro f ⟨p, hp, rfl⟩
    exact (Reference.continuous_polynomial_eval p).measurable
  pairs_w := by
    rintro f ⟨p, hp, rfl⟩ g ⟨q, hq, rfl⟩
    apply (pairIntegrable_momentMeasure P _ _).mpr
    exact integrable_eval_pair_of_zero
      (mem_interior_integrableExpSet_momentMeasure P (zero_mem_real_strip P)) p q
  pairs_ref := by
    rintro f ⟨p, hp, rfl⟩ g ⟨q, hq, rfl⟩
    apply (pairIntegrable_referenceMeasure P _ _).mpr
    exact integrable_eval_pair_of_zero
      (Reference.mem_interior_integrableExpSet_referenceMeasure P (zero_mem_real_strip P)) p q

theorem polynomialSpace_power_input (P : Parameters) (n k : ℕ) :
    InputMoments (baseMeasure P) (Reference.density P) (Reference.referenceDensity P)
      (polynomialSpace n) (fun x => x ^ k) where
  measurable := by fun_prop
  pairs_w := by
    rintro f ⟨p, hp, rfl⟩
    apply (pairIntegrable_momentMeasure P _ _).mpr
    simpa only [eval_pow, eval_X, evaluationMap_apply] using
      integrable_eval_pair_of_zero
        (mem_interior_integrableExpSet_momentMeasure P (zero_mem_real_strip P)) (X ^ k) p
  pairs_ref := by
    rintro f ⟨p, hp, rfl⟩
    apply (pairIntegrable_referenceMeasure P _ _).mpr
    simpa only [eval_pow, eval_X, evaluationMap_apply] using
      integrable_eval_pair_of_zero
        (Reference.mem_interior_integrableExpSet_referenceMeasure P (zero_mem_real_strip P)) (X ^ k) p

theorem polynomialSpace_exp_input (P : Parameters) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    InputMoments (baseMeasure P) (Reference.density P) (Reference.referenceDensity P)
      (polynomialSpace n) (fun x => Real.exp (ξ * x)) where
  measurable := by fun_prop
  pairs_w := by
    rintro f ⟨p, hp, rfl⟩
    apply (pairIntegrable_momentMeasure P _ _).mpr
    simpa only [evaluationMap_apply, mul_comm] using
      integrable_eval_mul_exp (mem_interior_integrableExpSet_momentMeasure P hξ) p
  pairs_ref := by
    rintro f ⟨p, hp, rfl⟩
    apply (pairIntegrable_referenceMeasure P _ _).mpr
    simpa only [evaluationMap_apply, mul_comm] using
      integrable_eval_mul_exp (Reference.mem_interior_integrableExpSet_referenceMeasure P hξ) p

/-- The projection of (x^n) onto lower degrees has the monic orthogonal
polynomial as its remainder. -/
def monicPowerProjection (m : Measure ℝ) (w : ℝ → ℝ) (n : ℕ)
    (q : ℝ[X]) (hqDegree : q.natDegree = n) (hqMonic : q.Monic)
    (hqOrth : ∀ p : ℝ[X], p.natDegree < n → weightedPair m w (evaluationMap q) (evaluationMap p) = 0) :
    Projection m w (polynomialSpace n) (fun x => x ^ n) where
  component := evaluationMap (X ^ n - q)
  mem_space := by
    apply Submodule.mem_map.mpr
    refine ⟨X ^ n - q, mem_degreeLT.mpr ?_, rfl⟩
    have hDeg : q.degree = ↑n := by rw [degree_eq_natDegree hqMonic.ne_zero, hqDegree]
    have h := degree_sub_lt ((degree_X_pow n).trans hDeg.symm) ((monic_X_pow n).ne_zero)
      (by rw [(monic_X_pow n).leadingCoeff, hqMonic.leadingCoeff])
    simpa only [degree_X_pow] using h
  orthogonal := by
    rintro f ⟨p, hp, rfl⟩
    have hR : ((fun x : ℝ => x ^ n) - evaluationMap (X ^ n - q)) = evaluationMap q := by
      funext x
      simp only [Pi.sub_apply, evaluationMap_apply, eval_sub, eval_pow, eval_X, sub_sub_cancel]
    rw [hR]
    by_cases hp0 : p = 0
    · simp [hp0, weightedPair]
    · exact hqOrth p ((natDegree_lt_iff_degree_lt hp0).mpr (mem_degreeLT.mp hp))

theorem monicPowerProjection_residual (m : Measure ℝ) (w : ℝ → ℝ) (n : ℕ)
    (q : ℝ[X]) (hqDegree : q.natDegree = n) (hqMonic : q.Monic) (hqOrth) :
    (monicPowerProjection m w n q hqDegree hqMonic hqOrth).residual = evaluationMap q := by
  funext x
  simp [Projection.residual, monicPowerProjection]

/-- Degree-truncated projection made from a monic orthogonal family. -/
def monicFamilyProjection (m : Measure ℝ) (w f : ℝ → ℝ) (p : ℕ → ℝ[X])
    (hDegree : ∀ j, (p j).natDegree = j) (hMonic : ∀ j, (p j).Monic) (n : ℕ)
    (hw : ∀ i j : Fin n, PairIntegrable m w (evaluationMap (p i)) (evaluationMap (p j)))
    (hf : ∀ i : Fin n, PairIntegrable m w f (evaluationMap (p i)))
    (hOrth : ∀ {i j : Fin n}, i ≠ j → weightedPair m w (evaluationMap (p i)) (evaluationMap (p j)) = 0)
    (hNorm : ∀ i : Fin n, weightedPair m w (evaluationMap (p i)) (evaluationMap (p i)) ≠ 0) :
    Projection m w (polynomialSpace n) f :=
  let Q := projectionOfOrthogonalFamily m w f (fun i : Fin n => evaluationMap (p i)) hw hf hOrth hNorm
  let hSpan := polynomialSpace_eq_span_monic p hDegree hMonic n
  ⟨Q.component, by rw [hSpan]; exact Q.mem_space,
    fun r hr => Q.orthogonal r (by rwa [hSpan] at hr)⟩

theorem monicFamilyProjection_component (m : Measure ℝ) (w f : ℝ → ℝ) (p : ℕ → ℝ[X])
    (hDegree : ∀ j, (p j).natDegree = j) (hMonic : ∀ j, (p j).Monic) (n : ℕ)
    (hw : ∀ i j : Fin n, PairIntegrable m w (evaluationMap (p i)) (evaluationMap (p j)))
    (hf : ∀ i : Fin n, PairIntegrable m w f (evaluationMap (p i)))
    (hOrth : ∀ {i j : Fin n}, i ≠ j → weightedPair m w (evaluationMap (p i)) (evaluationMap (p j)) = 0)
    (hNorm : ∀ i : Fin n, weightedPair m w (evaluationMap (p i)) (evaluationMap (p i)) ≠ 0)
    (x : ℝ) :
    (monicFamilyProjection m w f p hDegree hMonic n hw hf hOrth hNorm).component x =
      ∑ i : Fin n, (weightedPair m w f (evaluationMap (p i)) /
        weightedPair m w (evaluationMap (p i)) (evaluationMap (p i))) * (p i).eval x := by
  unfold monicFamilyProjection projectionOfOrthogonalFamily
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evaluationMap_apply]

def actualPowerProjection (P : Parameters) (n : ℕ) :
    Projection (baseMeasure P) (Reference.density P) (polynomialSpace n) (fun x => x ^ n) :=
  monicPowerProjection (baseMeasure P) (Reference.density P) n (FramedHankel.monicOrthogonal P n)
    (FramedHankel.monicOrthogonal_natDegree P n) (FramedHankel.monicOrthogonal_monic P n) (by
      intro p hp
      rw [weightedPair_momentMeasure]
      simp_rw [evaluationMap_apply, mul_comm]
      exact FramedHankel.integral_eval_mul_monicOrthogonal_eq_zero P p hp)

theorem actualPowerProjection_residual (P : Parameters) (n : ℕ) :
    (actualPowerProjection P n).residual = evaluationMap (FramedHankel.monicOrthogonal P n) :=
  monicPowerProjection_residual _ _ _ _ _ _ _

namespace Reference

def continuousPowerProjection (P : Parameters) (h : P.regime ≠ .antiferroelectric) (n : ℕ) :
    Projection (baseMeasure P) (referenceDensity P) (polynomialSpace n) (fun x => x ^ n) :=
  monicPowerProjection (baseMeasure P) (referenceDensity P) n (continuousOrthogonalPolynomial P n)
    (continuousOrthogonalPolynomial_natDegree_monic P n).1
    (continuousOrthogonalPolynomial_natDegree_monic P n).2 (by
      intro p hp
      rw [weightedPair_referenceMeasure]
      simp_rw [evaluationMap_apply, mul_comm]
      exact continuousOrthogonalPolynomial_orthogonal P h n p hp)

theorem continuousPowerProjection_residual (P : Parameters) (h : P.regime ≠ .antiferroelectric) (n : ℕ) :
    (continuousPowerProjection P h n).residual = evaluationMap (continuousOrthogonalPolynomial P n) :=
  monicPowerProjection_residual _ _ _ _ _ _ _

private theorem continuousPairing (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (i j : ℕ) :
    weightedPair (baseMeasure P) (referenceDensity P)
      (evaluationMap (continuousOrthogonalPolynomial P i))
      (evaluationMap (continuousOrthogonalPolynomial P j)) =
      if i = j then realContinuousNorm P i else 0 := by
  rw [weightedPair_referenceMeasure]
  simp only [evaluationMap_apply]
  rcases lt_trichotomy i j with hLT | rfl | hGT
  · rw [if_neg hLT.ne]
    apply continuousOrthogonalPolynomial_orthogonal P h
    rw [(continuousOrthogonalPolynomial_natDegree_monic P i).1]
    exact hLT
  · simp [realContinuousNorm, pow_two]
  · rw [if_neg hGT.ne']
    simp_rw [mul_comm ((continuousOrthogonalPolynomial P i).eval _)]
    apply continuousOrthogonalPolynomial_orthogonal P h
    rw [(continuousOrthogonalPolynomial_natDegree_monic P j).1]
    exact hGT

def continuousExponentialProjection (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Projection (baseMeasure P) (referenceDensity P) (polynomialSpace n) (fun x => Real.exp (ξ * x)) :=
  monicFamilyProjection (baseMeasure P) (referenceDensity P) (fun x => Real.exp (ξ * x))
    (continuousOrthogonalPolynomial P) (fun j => (continuousOrthogonalPolynomial_natDegree_monic P j).1)
    (fun j => (continuousOrthogonalPolynomial_natDegree_monic P j).2) n
    (fun i j => (pairIntegrable_referenceMeasure P _ _).mpr (integrable_eval_pair_of_zero
      (mem_interior_integrableExpSet_referenceMeasure P (zero_mem_real_strip P)) _ _))
    (fun i => (pairIntegrable_referenceMeasure P _ _).mpr (by
      simpa only [evaluationMap_apply, mul_comm] using integrable_eval_mul_exp
        (mem_interior_integrableExpSet_referenceMeasure P hξ) (continuousOrthogonalPolynomial P i)))
    (fun {i j} hij => (continuousPairing P h i j).trans (if_neg (fun heq => hij (Fin.ext heq))))
    (fun i => (continuousPairing P h i i).trans (if_pos rfl) ▸ (realContinuousNorm_pos P h i).ne')

theorem continuousExponentialProjection_residual (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    (continuousExponentialProjection P h n hξ).residual = referenceExponentialRemainder P n ξ := by
  funext x
  unfold Projection.residual continuousExponentialProjection
  simp only [Pi.sub_apply, referenceExponentialRemainder]
  rw [monicFamilyProjection_component (n := n) (hOrth := fun {i j} hij =>
    (continuousPairing P h i j).trans (if_neg (fun heq => hij (Fin.ext heq))))]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [continuousPairing P h, if_pos rfl, weightedPair_referenceMeasure]
  simp only [evaluationMap_apply, realPolynomialLaplace, mul_comm (Real.exp _)]

end Reference

/-- The real Laplace transform of a monic orthogonal polynomial for the original measure. -/
def orthogonalLaplace (P : Parameters) (n : ℕ) (ξ : ℝ) : ℝ :=
  ∫ x : ℝ, (FramedHankel.monicOrthogonal P n).eval x * Real.exp (ξ * x) ∂momentMeasure P

private theorem actualPairing (P : Parameters) (i j : ℕ) :
    weightedPair (baseMeasure P) (Reference.density P)
      (evaluationMap (FramedHankel.monicOrthogonal P i))
      (evaluationMap (FramedHankel.monicOrthogonal P j)) =
      if i = j then FramedHankel.monicOrthogonalNorm P i else 0 := by
  rw [weightedPair_momentMeasure]
  exact FramedHankel.monicOrthogonal_pairing P i j

def actualExponentialProjection (P : Parameters) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Projection (baseMeasure P) (Reference.density P) (polynomialSpace n) (fun x => Real.exp (ξ * x)) :=
  monicFamilyProjection (baseMeasure P) (Reference.density P) (fun x => Real.exp (ξ * x))
    (FramedHankel.monicOrthogonal P) (FramedHankel.monicOrthogonal_natDegree P)
    (FramedHankel.monicOrthogonal_monic P) n
    (fun i j => (pairIntegrable_momentMeasure P _ _).mpr (FramedHankel.integrable_eval_mul_momentMeasure P _ _))
    (fun i => (pairIntegrable_momentMeasure P _ _).mpr (by
      simpa only [evaluationMap_apply, mul_comm] using integrable_eval_mul_exp
        (mem_interior_integrableExpSet_momentMeasure P hξ) (FramedHankel.monicOrthogonal P i)))
    (fun {i j} hij => (actualPairing P i j).trans (if_neg (fun heq => hij (Fin.ext heq))))
    (fun i => (actualPairing P i i).trans (if_pos rfl) ▸ (FramedHankel.monicOrthogonalNorm_pos P i).ne')

theorem actualExponentialProjection_component (P : Parameters) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (x : ℝ) :
    (actualExponentialProjection P n hξ).component x =
      ∑ j ∈ Finset.range n, (orthogonalLaplace P j ξ / FramedHankel.monicOrthogonalNorm P j) *
        (FramedHankel.monicOrthogonal P j).eval x := by
  unfold actualExponentialProjection
  rw [monicFamilyProjection_component (n := n) (hOrth := fun {i j} hij =>
      (actualPairing P i j).trans (if_neg (fun heq => hij (Fin.ext heq)))),
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [actualPairing P, if_pos rfl, weightedPair_momentMeasure]
  simp only [evaluationMap_apply, orthogonalLaplace, mul_comm (Real.exp _)]

theorem component_pair_of_exponential_formula {m : Measure ℝ} {w f g : ℝ → ℝ}
    {n : ℕ} (P : Projection m w (polynomialSpace n) f) (Q : Projection m w (polynomialSpace n) g)
    (hS : ∀ p ∈ polynomialSpace n, ∀ q ∈ polynomialSpace n, PairIntegrable m w p q)
    (hf : ∀ p ∈ polynomialSpace n, PairIntegrable m w f p)
    (p : ℕ → ℝ[X]) (hDegree : ∀ j, (p j).natDegree = j) (hMonic : ∀ j, (p j).Monic)
    (L M N : ℕ → ℝ)
    (hL : ∀ j < n, weightedPair m w f (evaluationMap (p j)) = L j)
    (hQ : ∀ x, Q.component x =
      ∑ j ∈ Finset.range n, (M j / N j) * (p j).eval x) :
    weightedPair m w P.component Q.component = ∑ j ∈ Finset.range n, L j * M j / N j := by
  have hp (i : Fin n) : evaluationMap (p i) ∈ polynomialSpace n := by
    rw [polynomialSpace_eq_span_monic p hDegree hMonic n]
    exact Submodule.subset_span (mem_range_self i)
  have hComp : Q.component = ∑ i : Fin n, (M i / N i) • evaluationMap (p i) := by
    funext x
    simp only [hQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evaluationMap_apply]
    exact (Fin.sum_univ_eq_sum_range (fun j => M j / N j * (p j).eval x) n).symm
  rw [P.component_pair_eq_sum Q hS hf (fun i : Fin n => evaluationMap (p i))
    (fun i : Fin n => M i / N i) hp hComp,
    Fin.sum_univ_eq_sum_range (fun j => M j / N j * weightedPair m w f (evaluationMap (p j))) n]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hL i (Finset.mem_range.mp hi)]
  ring

theorem actualExponentialProjection_pair_components (P : Parameters) (n : ℕ) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    weightedPair (baseMeasure P) (Reference.density P)
      (actualExponentialProjection P n hξ).component (actualExponentialProjection P n hζ).component =
      ∑ j ∈ Finset.range n, orthogonalLaplace P j ξ * orthogonalLaplace P j ζ /
        FramedHankel.monicOrthogonalNorm P j := by
  apply component_pair_of_exponential_formula _ _ (polynomialSpace_momentSpace P n).pairs_w
    (polynomialSpace_exp_input P n hξ).pairs_w (FramedHankel.monicOrthogonal P)
    (FramedHankel.monicOrthogonal_natDegree P) (FramedHankel.monicOrthogonal_monic P)
    (fun j => orthogonalLaplace P j ξ) (fun j => orthogonalLaplace P j ζ)
    (FramedHankel.monicOrthogonalNorm P)
  · intro j hj
    rw [weightedPair_momentMeasure]
    simp only [evaluationMap_apply, orthogonalLaplace, mul_comm (Real.exp _)]
  · exact actualExponentialProjection_component P n hζ

namespace Reference

theorem continuousExponentialProjection_component (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (x : ℝ) :
    (continuousExponentialProjection P h n hξ).component x =
      ∑ j ∈ Finset.range n, (realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ξ /
        realContinuousNorm P j) * (continuousOrthogonalPolynomial P j).eval x := by
  have hEq := congrFun (continuousExponentialProjection_residual P h n hξ) x
  simp only [Projection.residual, Pi.sub_apply, referenceExponentialRemainder] at hEq
  linarith

theorem continuousExponentialProjection_pair_components (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (n : ℕ) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    weightedPair (baseMeasure P) (referenceDensity P)
      (continuousExponentialProjection P h n hξ).component (continuousExponentialProjection P h n hζ).component =
      ∑ j ∈ Finset.range n, realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ξ *
        realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ζ / realContinuousNorm P j := by
  apply component_pair_of_exponential_formula _ _ (polynomialSpace_momentSpace P n).pairs_ref
    (polynomialSpace_exp_input P n hξ).pairs_ref (continuousOrthogonalPolynomial P)
    (fun j => (continuousOrthogonalPolynomial_natDegree_monic P j).1)
    (fun j => (continuousOrthogonalPolynomial_natDegree_monic P j).2)
    (fun j => realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ξ)
    (fun j => realPolynomialLaplace P (continuousOrthogonalPolynomial P j) ζ)
    (realContinuousNorm P)
  · intro j hj
    rw [weightedPair_referenceMeasure]
    simp only [evaluationMap_apply, realPolynomialLaplace, mul_comm (Real.exp _)]
  · exact continuousExponentialProjection_component P h n hζ

end Reference

end

end SixVertexJams.Spectral
