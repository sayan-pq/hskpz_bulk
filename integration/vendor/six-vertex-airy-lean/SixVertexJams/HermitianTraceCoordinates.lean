import SixVertexJams.HermitianRealCoordinates

/-!
# The trace inner product in independent Hermitian coordinates
-/

namespace SixVertexJams.Dyson

open Set Matrix Complex
open scoped ComplexConjugate BigOperators

noncomputable section

def upperPairSquare {n : ℕ} (z : HermitianCoordinate n → ℝ) (ij : UpperPair n) : ℝ :=
  z (.inr (ij, false)) ^ 2 + z (.inr (ij, true)) ^ 2

theorem normSq_upperHemCoords {n : ℕ} (z : HermitianCoordinate n → ℝ) (ij : UpperPair n) :
    Complex.normSq (upperHemCoords z ij.val.1 ij.val.2 ij.property) = upperPairSquare z ij / 2 := by
  rw [upperHemCoords, normSq_div, normSq_ofReal]
  rw [← pow_two (Real.sqrt 2), Real.sq_sqrt (by norm_num)]
  congr 1
  simp [Complex.normSq_apply, upperPairSquare, pow_two]

private theorem trace_sq_eq_sum_normSq {n : ℕ} (A : HermitianMatrix (Fin n)) :
    (A.val * A.val).trace.re = ∑ i, ∑ j, Complex.normSq (A.val i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← A.property.apply j i]
  change (A.val i j * conj (A.val i j)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re]

private theorem normSq_hermitianOfCoordinates_pointwise {n : ℕ} (z : HermitianCoordinate n → ℝ)
    (i j : Fin n) :
    Complex.normSq ((hermitianOfCoordinates z).val i j) =
      (if i = j then (z (.inl i)) ^ 2 else 0) +
      (if h : i < j then upperPairSquare z ⟨(i, j), h⟩ / 2 else 0) +
      (if h : j < i then upperPairSquare z ⟨(j, i), h⟩ / 2 else 0) := by
  change Complex.normSq (if h : i < j then upperHemCoords z i j h else
    if h : j < i then conj (upperHemCoords z j i h) else (z (.inl i) : ℂ)) = _
  rcases lt_trichotomy i j with hij | hij | hji
  · rw [dif_pos hij, if_neg hij.ne, dif_pos hij, dif_neg (not_lt.mpr hij.le), zero_add, add_zero]
    exact normSq_upperHemCoords z ⟨(i, j), hij⟩
  · subst j
    simp [Complex.normSq_ofReal, pow_two]
  · rw [dif_neg (not_lt.mpr hji.le), dif_pos hji, if_neg hji.ne.symm, dif_neg (not_lt.mpr hji.le),
      dif_pos hji, zero_add, zero_add, Complex.normSq_conj]
    exact normSq_upperHemCoords z ⟨(j, i), hji⟩

private theorem sum_upperPairSquares {n : ℕ} (z : HermitianCoordinate n → ℝ) :
    (∑ i, ∑ j, if h : i < j then upperPairSquare z ⟨(i, j), h⟩ / 2 else 0) =
      ∑ ij : UpperPair n, upperPairSquare z ij / 2 := by
  let F (ij : Fin n × Fin n) := if h : ij.1 < ij.2 then upperPairSquare z ⟨ij, h⟩ / 2 else 0
  calc
    _ = ∑ ij, F ij := (Fintype.sum_prod_type F).symm
    _ = ∑ ij with ij.1 < ij.2, F ij := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ij _
      by_cases h : ij.1 < ij.2 <;> simp [F, h]
    _ = ∑ ij : UpperPair n, F ij.val :=
      Finset.sum_subtype _ (fun ij => by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ij _
      simp [F, ij.property]

/-- Squared Euclidean length of the independent coordinates equals
the trace-square in the Hermitian matrix representation. -/
theorem trace_sq_hermitianOfCoordinates {n : ℕ} (z : HermitianCoordinate n → ℝ) :
    (((hermitianOfCoordinates z).val) ^ 2).trace.re = ∑ k, z k ^ 2 := by
  rw [pow_two, trace_sq_eq_sum_normSq]
  simp_rw [normSq_hermitianOfCoordinates_pointwise]
  simp only [Finset.sum_add_distrib]
  have hD : (∑ i : Fin n, ∑ j : Fin n, if i = j then z (.inl i) ^ 2 else 0) =
      ∑ i : Fin n, z (.inl i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hL : (∑ i, ∑ j, if h : j < i then upperPairSquare z ⟨(j, i), h⟩ / 2 else 0) =
      ∑ ij : UpperPair n, upperPairSquare z ij / 2 := by
    rw [Finset.sum_comm]
    exact sum_upperPairSquares z
  rw [hD, hL, sum_upperPairSquares, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hR : (∑ ij : UpperPair n, ∑ b : Bool, z (.inr (ij, b)) ^ 2) =
      ∑ ij : UpperPair n, upperPairSquare z ij := by
    apply Finset.sum_congr rfl
    intro ij _
    simp [upperPairSquare, add_comm]
  rw [hR, add_assoc, ← Finset.sum_add_distrib]
  apply congrArg (fun y : ℝ => (∑ i : Fin n, z (.inl i) ^ 2) + y)
  apply Finset.sum_congr rfl
  intro ij _
  ring

end

end SixVertexJams.Dyson
