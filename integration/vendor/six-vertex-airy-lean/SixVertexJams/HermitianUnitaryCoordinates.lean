import Mathlib.LinearAlgebra.UnitaryGroup
import SixVertexJams.HermitianTraceCoordinates
import SixVertexJams.HermitianRadialLaplacian

/-!
# Unitary conjugation acts orthogonally on the real Hermitian coordinates
-/

namespace SixVertexJams.Dyson

open Matrix Complex Polynomial
open scoped ComplexConjugate BigOperators

noncomputable section

theorem hermitianOfCoordinates_injective {n : ℕ} :
    Function.Injective (@hermitianOfCoordinates n) := fun _ _ h => by
  simpa only [coordinatesOfHermitian_hermitianOfCoordinates] using congrArg coordinatesOfHermitian h

theorem hermitianOfCoordinates_add {n : ℕ} (x y : HermitianCoordinate n → ℝ) :
    (hermitianOfCoordinates (x + y)).val =
      (hermitianOfCoordinates x).val + (hermitianOfCoordinates y).val := by
  have hA (i j : Fin n) (hij : i < j) :
      upperHemCoords (x + y) i j hij = upperHemCoords x i j hij + upperHemCoords y i j hij := by
    simp only [upperHemCoords, Pi.add_apply, Complex.ofReal_add]
    ring
  ext i j
  change (if h : i < j then upperHemCoords (x + y) i j h else
      if h : j < i then conj (upperHemCoords (x + y) j i h) else ((x + y) (.inl i) : ℂ)) =
    ((if h : i < j then upperHemCoords x i j h else
      if h : j < i then conj (upperHemCoords x j i h) else (x (.inl i) : ℂ)) +
     (if h : i < j then upperHemCoords y i j h else
      if h : j < i then conj (upperHemCoords y j i h) else (y (.inl i) : ℂ)))
  rcases lt_trichotomy i j with hij | hij | hji
  · simp [hij, hA]
  · subst j
    simp
  · simp [hji, not_lt.mpr hji.le, hA]

theorem hermitianOfCoordinates_smul {n : ℕ} (c : ℝ) (x : HermitianCoordinate n → ℝ) :
    (hermitianOfCoordinates (c • x)).val = c • (hermitianOfCoordinates x).val := by
  have hA (i j : Fin n) (hij : i < j) :
      upperHemCoords (c • x) i j hij = c • upperHemCoords x i j hij := by
    simp only [upperHemCoords, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    ring
  ext i j
  change (if h : i < j then upperHemCoords (c • x) i j h else
      if h : j < i then conj (upperHemCoords (c • x) j i h) else ((c • x) (.inl i) : ℂ)) =
    c • (if h : i < j then upperHemCoords x i j h else
      if h : j < i then conj (upperHemCoords x j i h) else (x (.inl i) : ℂ))
  rcases lt_trichotomy i j with hij | hij | hji
  · simp [hij, hA]
  · subst j
    simp [Complex.real_smul]
  · simp [hji, not_lt.mpr hji.le, hA, Complex.real_smul]

def unitaryConjugateHermitian {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : HermitianMatrix (Fin n)) : HermitianMatrix (Fin n) :=
  ⟨(U : Matrix (Fin n) (Fin n) ℂ) * A.val * star (U : Matrix (Fin n) (Fin n) ℂ), by
    rw [Matrix.star_eq_conjTranspose]
    exact isHermitian_mul_mul_conjTranspose _ A.property⟩

private def unitaryCoordinatesFun {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : HermitianCoordinate n → ℝ) : HermitianCoordinate n → ℝ :=
  coordinatesOfHermitian (unitaryConjugateHermitian U (hermitianOfCoordinates z))

private theorem matrix_unitaryCoordinatesFun {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : HermitianCoordinate n → ℝ) :
    hermitianOfCoordinates (unitaryCoordinatesFun U z) =
      unitaryConjugateHermitian U (hermitianOfCoordinates z) :=
  hermitianOfCoordinates_coordinatesOfHermitian _

/-- The action of a unitary matrix on real Hermitian coordinates is linear
and invertible. -/
def unitaryHermitianCoordinates {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (HermitianCoordinate n → ℝ) ≃ₗ[ℝ] (HermitianCoordinate n → ℝ) where
  toFun := unitaryCoordinatesFun U
  invFun := unitaryCoordinatesFun (star U)
  left_inv z := by
    apply hermitianOfCoordinates_injective
    rw [matrix_unitaryCoordinatesFun, matrix_unitaryCoordinatesFun]
    apply Subtype.ext
    let u := (U : Matrix (Fin n) (Fin n) ℂ)
    let A := (hermitianOfCoordinates z).val
    change star u * (u * A * star u) * star (star u) = A
    rw [star_star]
    calc
      _ = (star u * u) * A * (star u * u) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Unitary.coe_star_mul_self U, Matrix.one_mul, Matrix.mul_one]
  right_inv z := by
    apply hermitianOfCoordinates_injective
    rw [matrix_unitaryCoordinatesFun, matrix_unitaryCoordinatesFun]
    apply Subtype.ext
    let u := (U : Matrix (Fin n) (Fin n) ℂ)
    let A := (hermitianOfCoordinates z).val
    change u * (star u * A * star (star u)) * star u = A
    rw [star_star]
    have hInv : u * star u = 1 := Unitary.coe_mul_star_self U
    calc
      _ = (u * star u) * A * (u * star u) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hInv, Matrix.one_mul, Matrix.mul_one]
  map_add' x y := by
    apply hermitianOfCoordinates_injective
    apply Subtype.ext
    rw [hermitianOfCoordinates_add, matrix_unitaryCoordinatesFun,
      matrix_unitaryCoordinatesFun, matrix_unitaryCoordinatesFun]
    change (U : Matrix (Fin n) (Fin n) ℂ) * (hermitianOfCoordinates (x + y)).val * star (U : Matrix (Fin n) (Fin n) ℂ)
      = _
    rw [hermitianOfCoordinates_add, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c x := by
    apply hermitianOfCoordinates_injective
    apply Subtype.ext
    rw [hermitianOfCoordinates_smul, matrix_unitaryCoordinatesFun, matrix_unitaryCoordinatesFun]
    change (U : Matrix (Fin n) (Fin n) ℂ) * (hermitianOfCoordinates (c • x)).val * star (U : Matrix (Fin n) (Fin n) ℂ)
      = _
    rw [hermitianOfCoordinates_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem hermitianOfCoordinates_unitaryHermitianCoordinates {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : HermitianCoordinate n → ℝ) :
    hermitianOfCoordinates (unitaryHermitianCoordinates U z) =
      unitaryConjugateHermitian U (hermitianOfCoordinates z) :=
  matrix_unitaryCoordinatesFun U z

theorem unitaryHermitianCoordinates_inv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : HermitianCoordinate n → ℝ) :
    (unitaryHermitianCoordinates U).symm z = unitaryHermitianCoordinates (star U) z := rfl

theorem sum_sq_unitaryHermitianCoordinates {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : HermitianCoordinate n → ℝ) :
    (∑ i, (unitaryHermitianCoordinates U z i) ^ 2) = ∑ i, z i ^ 2 := by
  rw [← trace_sq_hermitianOfCoordinates, ← trace_sq_hermitianOfCoordinates,
    hermitianOfCoordinates_unitaryHermitianCoordinates]
  let u := (U : Matrix (Fin n) (Fin n) ℂ)
  let A := (hermitianOfCoordinates z).val
  change ((u * A * star u) ^ 2).trace.re = (A ^ 2).trace.re
  have hInv : star u * u = 1 := Unitary.coe_star_mul_self U
  have hSq : (u * A * star u) ^ 2 = u * (A ^ 2) * star u := by
    rw [pow_two, pow_two]
    calc
      _ = u * A * (star u * u) * A * star u := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hInv, Matrix.mul_one, Matrix.mul_assoc u]
  rw [hSq, Matrix.trace_mul_comm (u * A ^ 2), ← Matrix.mul_assoc, hInv, Matrix.one_mul]

theorem sum_mul_unitaryHermitianCoordinates {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x y : HermitianCoordinate n → ℝ) :
    (∑ i, unitaryHermitianCoordinates U x i * unitaryHermitianCoordinates U y i) =
      ∑ i, x i * y i := by
  let S := unitaryHermitianCoordinates U
  have hE (a b : HermitianCoordinate n → ℝ) :
      (∑ i, (a i + b i) ^ 2) = (∑ i, (a i) ^ 2) + (∑ i, (b i) ^ 2) + 2 * ∑ i, a i * b i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h := sum_sq_unitaryHermitianCoordinates U (x + y)
  change (∑ i, (S (x + y) i) ^ 2) = ∑ i, ((x + y) i) ^ 2 at h
  rw [map_add] at h
  simp only [Pi.add_apply, hE, S] at h
  rw [sum_sq_unitaryHermitianCoordinates, sum_sq_unitaryHermitianCoordinates] at h
  linarith only [h]

theorem charpoly_unitaryConjugateHermitian {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : HermitianMatrix (Fin n)) :
    (unitaryConjugateHermitian U A).val.charpoly = A.val.charpoly := by
  let u := (U : Matrix (Fin n) (Fin n) ℂ)
  have hInv : star u * u = 1 := Unitary.coe_star_mul_self U
  change (u * A.val * star u).charpoly = _
  rw [Matrix.charpoly_mul_comm (u * A.val), ← Matrix.mul_assoc, hInv, Matrix.one_mul]

theorem finiteIncreasingEigenvalues_unitaryConjugateHermitian {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (A : HermitianMatrix (Fin n)) :
    finiteIncreasingEigenvalues (unitaryConjugateHermitian U A) = finiteIncreasingEigenvalues A := by
  let B := unitaryConjugateHermitian U A
  have hP : B.val.charpoly = A.val.charpoly := charpoly_unitaryConjugateHermitian U A
  have h : (B.val.charpoly.roots.map (RCLike.re : ℂ → ℝ)).sort (· ≥ ·) =
      (A.val.charpoly.roots.map (RCLike.re : ℂ → ℝ)).sort (· ≥ ·) :=
    congrArg (fun p : ℂ[X] => (p.roots.map (RCLike.re : ℂ → ℝ)).sort (· ≥ ·)) hP
  rw [B.property.sort_roots_charpoly_eq_eigenvalues₀, A.property.sort_roots_charpoly_eq_eigenvalues₀] at h
  have hE := List.ofFn_injective h
  funext i
  exact congrFun hE _

theorem hermitianSpectralFunction_unitaryHermitianCoordinates {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (f : (Fin n → ℝ) → ℝ) (z : HermitianCoordinate n → ℝ) :
    hermitianSpectralFunction f (unitaryHermitianCoordinates U z) = hermitianSpectralFunction f z := by
  unfold hermitianSpectralFunction
  rw [hermitianOfCoordinates_unitaryHermitianCoordinates, finiteIncreasingEigenvalues_unitaryConjugateHermitian]

end

end SixVertexJams.Dyson
