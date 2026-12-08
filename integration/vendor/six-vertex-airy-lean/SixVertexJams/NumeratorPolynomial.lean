import SixVertexJams.IzerginNumerator
import SixVertexJams.RowPolynomial

open scoped BigOperators

namespace SixVertexJams.Inhomogeneous

open Polynomial

noncomputable section

/-- The coefficient of a first-row entry in the cleared determinant, including
its constant turn weight. The cofactor is independent of that row's shift. -/
def numeratorCofactor {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  (-1 : ℝ) ^ j.val * P.c *
    ((clearedMatrix P (Fin.cons 0 xi) zeta).submatrix Fin.succ j.succAbove).det

private theorem clearedMatrix_cofactor_eq {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (x : ℝ) (j : Fin (N + 1)) :
    (clearedMatrix P (Fin.cons x xi) zeta).submatrix Fin.succ j.succAbove =
      (clearedMatrix P (Fin.cons 0 xi) zeta).submatrix Fin.succ j.succAbove := by
  ext i k
  simp [clearedMatrix]

theorem numerator_eq_cofactor_sum {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) (x : ℝ) :
    numerator P (Fin.cons x xi) zeta =
      ∑ j, numeratorCofactor P xi zeta j *
        ∏ c ∈ Finset.univ.erase j, cellProduct P (x + zeta c) := by
  rw [numerator, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [clearedMatrix_cofactor_eq P xi zeta x]
  simp only [clearedMatrix, Matrix.of_apply, Fin.cons_zero, numeratorCofactor]
  ring

/-- The numerator polynomial obtained by replacing the two spectral weights
at each non-erased first-row rapidity by polynomials. -/
def numeratorPolynomial {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (P : Spectral.Parameters) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (a b : Fin (N + 1) → R[X]) : R[X] :=
  ∑ j : Fin (N + 1), C (lift (numeratorCofactor P xi zeta j)) *
    ∏ c ∈ Finset.univ.erase j, (a c * b c)

theorem numeratorPolynomial_natDegree_le {N : ℕ} {R : Type*} [CommRing R]
    (lift : ℝ →+* R) (P : Spectral.Parameters) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (a b : Fin (N + 1) → R[X])
    (ha : ∀ c, (a c).natDegree ≤ 1) (hb : ∀ c, (b c).natDegree ≤ 1) :
    (numeratorPolynomial lift P xi zeta a b).natDegree ≤ 2 * N := by
  unfold numeratorPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j _
  calc
    _ ≤ (∏ c ∈ Finset.univ.erase j, (a c * b c)).natDegree := natDegree_C_mul_le _ _
    _ ≤ ∑ c ∈ Finset.univ.erase j, (a c * b c).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _ ∈ Finset.univ.erase j, 2 := by
      apply Finset.sum_le_sum
      intro c _
      exact natDegree_mul_le.trans (Nat.add_le_add (ha c) (hb c))
    _ = 2 * N := by simp [Finset.card_erase_of_mem (Finset.mem_univ j), Nat.mul_comm]

theorem eval_numeratorPolynomial {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (P : Spectral.Parameters) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ)
    (a b : Fin (N + 1) → R[X]) (x : ℝ) (z gauge : R)
    (ha : ∀ c, (a c).eval z = gauge * lift (P.aAt (x + zeta c)))
    (hb : ∀ c, (b c).eval z = gauge * lift (P.bAt (x + zeta c))) :
    (numeratorPolynomial lift P xi zeta a b).eval z =
      gauge ^ (2 * N) * lift (numerator P (Fin.cons x xi) zeta) := by
  rw [numeratorPolynomial, eval_finsetSum, numerator_eq_cofactor_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, eval_prod]
  have hEval (c : Fin (N + 1)) :
      (a c * b c).eval z = gauge ^ 2 * lift (cellProduct P (x + zeta c)) := by
    rw [eval_mul, ha, hb, cellProduct, map_mul]
    ring
  simp_rw [hEval]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, ← pow_mul]
  simp only [map_mul, map_prod]
  ring

/-- Numerator polynomial in the critical first-row shift. -/
def criticalNumeratorPolynomial {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) : ℝ[X] :=
  numeratorPolynomial (RingHom.id ℝ) P xi zeta
    (fun c => C (P.gammaMinus - zeta c) - X)
    (fun c => C (P.gammaPlus + zeta c) + X)

theorem criticalNumeratorPolynomial_natDegree_le {N : ℕ} (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) :
    (criticalNumeratorPolynomial P xi zeta).natDegree ≤ 2 * N := by
  unfold criticalNumeratorPolynomial
  apply numeratorPolynomial_natDegree_le
  · intro c
    exact (natDegree_sub_le _ _).trans (by simp)
  · intro c
    exact (natDegree_add_le _ _).trans (by simp)

theorem criticalNumeratorPolynomial_eval {N : ℕ} (P : Spectral.Parameters)
    (h : P.regime = .critical) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (x : ℝ) :
    (criticalNumeratorPolynomial P xi zeta).eval x = numerator P (Fin.cons x xi) zeta := by
  unfold criticalNumeratorPolynomial
  have hp := eval_numeratorPolynomial (RingHom.id ℝ) P xi zeta
    (fun c => C (P.gammaMinus - zeta c) - X) (fun c => C (P.gammaPlus + zeta c) + X)
    x x 1
    (fun c => by simp [Spectral.Parameters.aAt, h, Spectral.sine]; ring)
    (fun c => by simp [Spectral.Parameters.bAt, h, Spectral.sine]; ring)
  simpa using hp

def transformedNumeratorPolynomial {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (exp : ℝ → R) (amp : R) (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) : R[X] :=
  numeratorPolynomial lift P xi zeta
    (fun c => spectralDifferencePolynomial exp amp (P.gammaMinus - zeta c))
    (fun c => spectralSumPolynomial exp amp (P.gammaPlus + zeta c))

theorem transformedNumeratorPolynomial_natDegree_le {N : ℕ} {R : Type*} [CommRing R]
    (lift : ℝ →+* R) (exp : ℝ → R) (amp : R) (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) :
    (transformedNumeratorPolynomial lift exp amp P xi zeta).natDegree ≤ 2 * N := by
  apply numeratorPolynomial_natDegree_le
  · exact fun c => spectralDifferencePolynomial_natDegree_le exp amp (P.gammaMinus - zeta c)
  · exact fun c => spectralSumPolynomial_natDegree_le exp amp (P.gammaPlus + zeta c)

theorem transformedNumeratorPolynomial_eval {N : ℕ} {R : Type*} [CommRing R] (lift : ℝ →+* R)
    (exp : ℝ → R) (hAdd : ∀ x y, exp (x + y) = exp x * exp y) (amp : R) (P : Spectral.Parameters)
    (hSine : ∀ u, lift (Spectral.sine P.regime u) = amp * (exp u - exp (-u)))
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (x : ℝ) :
    (transformedNumeratorPolynomial lift exp amp P xi zeta).eval (exp (2 * x)) =
      exp x ^ (2 * N) * lift (numerator P (Fin.cons x xi) zeta) := by
  apply eval_numeratorPolynomial
  · exact fun c => spectralDifferencePolynomial_eval_aAt lift exp hAdd amp P hSine (zeta c) x
  · exact fun c => spectralSumPolynomial_eval_bAt lift exp hAdd amp P hSine (zeta c) x

def antiferroelectricNumeratorPolynomial {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) : ℝ[X] :=
  transformedNumeratorPolynomial (RingHom.id ℝ) Real.exp (1 / 2) P xi zeta

theorem antiferroelectricNumeratorPolynomial_natDegree_le {N : ℕ} (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) :
    (antiferroelectricNumeratorPolynomial P xi zeta).natDegree ≤ 2 * N :=
  transformedNumeratorPolynomial_natDegree_le _ _ _ _ _ _

theorem antiferroelectricNumeratorPolynomial_eval {N : ℕ} (P : Spectral.Parameters)
    (h : P.regime = .antiferroelectric) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (x : ℝ) :
    (antiferroelectricNumeratorPolynomial P xi zeta).eval (Real.exp (2 * x)) =
      Real.exp x ^ (2 * N) * numerator P (Fin.cons x xi) zeta :=
  transformedNumeratorPolynomial_eval (RingHom.id ℝ) Real.exp Real.exp_add (1 / 2) P
    (antiferroelectric_sine_exponential P h) xi zeta x

def disorderedNumeratorPolynomial {N : ℕ} (P : Spectral.Parameters) (xi : Fin N → ℝ)
    (zeta : Fin (N + 1) → ℝ) : ℂ[X] :=
  transformedNumeratorPolynomial Complex.ofRealHom disorderedExponential (-Complex.I / 2)
    P xi zeta

theorem disorderedNumeratorPolynomial_natDegree_le {N : ℕ} (P : Spectral.Parameters)
    (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) :
    (disorderedNumeratorPolynomial P xi zeta).natDegree ≤ 2 * N :=
  transformedNumeratorPolynomial_natDegree_le _ _ _ _ _ _

theorem disorderedNumeratorPolynomial_eval {N : ℕ} (P : Spectral.Parameters)
    (h : P.regime = .disordered) (xi : Fin N → ℝ) (zeta : Fin (N + 1) → ℝ) (x : ℝ) :
    (disorderedNumeratorPolynomial P xi zeta).eval (disorderedExponential (2 * x)) =
      disorderedExponential x ^ (2 * N) * (numerator P (Fin.cons x xi) zeta : ℂ) :=
  transformedNumeratorPolynomial_eval Complex.ofRealHom disorderedExponential
    disorderedExponential_add (-Complex.I / 2) P (disordered_sine_exponential P h) xi zeta x

end

end SixVertexJams.Inhomogeneous
