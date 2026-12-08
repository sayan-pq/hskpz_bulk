import SixVertexJams.BoundaryTransform
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Framed Hankel determinants

The Schur complement and the orthogonal change of polynomial basis yield the
finite-dimensional reduction used in (2.31)–(2.32).
-/

namespace SixVertexJams.FramedHankel

open Matrix MeasureTheory
open scoped BigOperators Matrix

noncomputable section

section MatrixAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝕜 : Type*} [Field 𝕜]

/-- The matrix quadratic pairing with distinct left and right vectors. -/
def bilinear (G : Matrix ι ι 𝕜) (l r : ι → 𝕜) : 𝕜 :=
  (replicateRow (Fin 1) l * G * replicateCol (Fin 1) r) 0 0

/-- The bordered matrix of moments, with the new row and column first. -/
def framed (G : Matrix ι ι 𝕜) (l r : ι → 𝕜) (m : 𝕜) :
    Matrix (Sum (Fin 1) ι) (Sum (Fin 1) ι) 𝕜 :=
  Matrix.fromBlocks (Matrix.of (fun _ _ => m)) (replicateRow (Fin 1) l) (replicateCol (Fin 1) r) G

theorem det_framed (G : Matrix ι ι 𝕜) [Invertible G] (l r : ι → 𝕜) (m : 𝕜) :
    (framed G l r m).det = G.det * (m - bilinear G⁻¹ l r) := by
  rw [framed, det_fromBlocks₂₂, invOf_eq_nonsing_inv, det_fin_one]
  rfl

theorem det_ne_zero_of_orthogonal_basis (G T : Matrix ι ι 𝕜)
    (h : ι → 𝕜) (hNorm : ∀ j, h j ≠ 0) (hT : T * G * Tᵀ = diagonal h) :
    G.det ≠ 0 := by
  have hh : (diagonal h).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hNorm i
  intro hzero
  apply hh
  rw [← hT]
  simp [Matrix.det_mul, hzero]

theorem inverse_of_orthogonal_basis (G T : Matrix ι ι 𝕜) [Invertible T]
    (h : ι → 𝕜) (hNorm : ∀ j, h j ≠ 0) (hT : T * G * Tᵀ = diagonal h) :
    G⁻¹ = Tᵀ * diagonal (fun j => (h j)⁻¹) * T := by
  have ht : IsUnit T.det := isUnit_det_of_invertible T
  have ht' : IsUnit Tᵀ.det := by simpa only [det_transpose] using ht
  have hDiag : (diagonal h)⁻¹ = diagonal (fun j => (h j)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hNorm i]
    · simp [hij]
  rw [← hDiag, ← hT, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have ha : Tᵀ * ((Tᵀ)⁻¹ * (G⁻¹ * T⁻¹)) * T =
      (Tᵀ * (Tᵀ)⁻¹) * G⁻¹ * (T⁻¹ * T) := by
    simp only [Matrix.mul_assoc]
  rw [ha, mul_nonsing_inv _ ht', nonsing_inv_mul _ ht, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq ι] in
private theorem row_mul_transpose (T : Matrix ι ι 𝕜) (l : ι → 𝕜) :
    replicateRow (Fin 1) l * Tᵀ = replicateRow (Fin 1) (T *ᵥ l) := by
  ext i j
  simp only [Matrix.mul_apply, replicateRow_apply, transpose_apply, mulVec, dotProduct]
  simp only [mul_comm]

omit [DecidableEq ι] in
private theorem mul_column (T : Matrix ι ι 𝕜) (r : ι → 𝕜) :
    T * replicateCol (Fin 1) r = replicateCol (Fin 1) (T *ᵥ r) := by
  ext i j
  simp only [Matrix.mul_apply, replicateCol_apply, mulVec, dotProduct]

/-- The correction in (2.31) in any orthogonal polynomial coordinate system. -/
theorem bilinear_inverse_eq_orthogonal_sum (G T : Matrix ι ι 𝕜) [Invertible T]
    (h l r : ι → 𝕜) (hNorm : ∀ j, h j ≠ 0) (hT : T * G * Tᵀ = diagonal h) :
    bilinear G⁻¹ l r = ∑ j, (T *ᵥ l) j * (T *ᵥ r) j / h j := by
  rw [inverse_of_orthogonal_basis G T h hNorm hT]
  unfold bilinear
  have ha : replicateRow (Fin 1) l * (Tᵀ * diagonal (fun j => (h j)⁻¹) * T) *
        replicateCol (Fin 1) r =
      (replicateRow (Fin 1) l * Tᵀ) * diagonal (fun j => (h j)⁻¹) *
        (T * replicateCol (Fin 1) r) := by simp only [Matrix.mul_assoc]
  rw [ha, row_mul_transpose, mul_column, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  simp only [replicateRow_apply, replicateCol_apply, div_eq_mul_inv]
  ring

theorem det_updateRow_eq_bilinear_coeff (G : Matrix ι ι 𝕜) (hG : IsUnit G.det)
    (i : ι) (v : ι → 𝕜) :
    (G.updateRow i v).det = G.det * (v ᵥ* G⁻¹) i := by
  let w := v ᵥ* G⁻¹
  have hw : w ᵥ* G = v := by
    unfold w
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one]
  have hv : (∑ k, w k • G k) = v := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact congrFun hw j
  calc
    _ = (G.updateRow i (∑ k, w k • G k)).det := by rw [hv]
    _ = _ := by rw [Matrix.det_updateRow_sum, smul_eq_mul, mul_comm]

/-- Replacing a monomial row by the corresponding Laplace moments leaves its
determinant multiplied by the Laplace moment divided by the squared norm. -/
theorem det_single_border (G T : Matrix ι ι 𝕜) [Invertible T] (h v : ι → 𝕜) (i : ι)
    (hNorm : ∀ j, h j ≠ 0) (hT : T * G * Tᵀ = diagonal h)
    (hColumn : ∀ j, T j i = if j = i then 1 else 0) :
    (G.updateRow i v).det = G.det * ((T *ᵥ v) i / h i) := by
  have hG := isUnit_iff_ne_zero.mpr (det_ne_zero_of_orthogonal_basis G T h hNorm hT)
  rw [det_updateRow_eq_bilinear_coeff G hG, inverse_of_orthogonal_basis G T h hNorm hT]
  simp only [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  have hi (w : ι → 𝕜) : (w ᵥ* T) i = w i := by
    simp [Matrix.vecMul, dotProduct, hColumn]
  rw [hi, Matrix.vecMul_diagonal, div_eq_mul_inv]

end MatrixAlgebra

section Moments

variable {n : ℕ}

/-- The Hankel matrix for the monomials of degrees below (n). -/
def gram (μ : Measure ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ x, x ^ i.val * x ^ j.val ∂μ

/-- Rows of the coefficient matrix encode the polynomial basis. -/
def basisEval (T : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (x : ℝ) : ℝ :=
  ∑ i, T j i * x ^ i.val

def monomialLaplace (μ : Measure ℝ) (n : ℕ) (u : ℝ) (i : Fin n) : ℝ :=
  ∫ x, x ^ i.val * Real.exp (u * x) ∂μ

def basisLaplace (μ : Measure ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) (j : Fin n) : ℝ :=
  ∫ x, basisEval T j x * Real.exp (u * x) ∂μ

theorem basisLaplace_eq_mulVec (μ : Measure ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (u : ℝ)
    (hInt : ∀ i : Fin n, Integrable (fun x => x ^ i.val * Real.exp (u * x)) μ) :
    basisLaplace μ T u = T *ᵥ monomialLaplace μ n u := by
  funext j
  unfold basisLaplace basisEval monomialLaplace
  simp only [Finset.sum_mul, Matrix.mulVec, dotProduct]
  have hFun (i : Fin n) (x : ℝ) :
      T j i * x ^ i.val * Real.exp (u * x) =
        T j i * (x ^ i.val * Real.exp (u * x)) := by ring
  simp_rw [hFun]
  rw [integral_finsetSum Finset.univ (fun i _ => (hInt i).const_mul _)]
  simp only [integral_const_mul]

theorem integral_basisEval_mul (μ : Measure ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hInt : ∀ i j : Fin n, Integrable (fun x => x ^ i.val * x ^ j.val) μ) (i j : Fin n) :
    (∫ x, basisEval T i x * basisEval T j x ∂μ) = (T * gram μ n * Tᵀ) i j := by
  unfold basisEval
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hFun (a b : Fin n) (x : ℝ) :
      (T i a * x ^ a.val) * (T j b * x ^ b.val) =
        (T i a * T j b) * (x ^ a.val * x ^ b.val) := by ring
  simp_rw [hFun]
  rw [integral_finsetSum Finset.univ (fun b _ =>
    integrable_finsetSum Finset.univ (fun a _ => (hInt a b).const_mul _))]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, gram]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_finsetSum Finset.univ (fun a _ => (hInt a b).const_mul _)]
  simp only [integral_const_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem gram_eq_diagonal (μ : Measure ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (hInt : ∀ i j : Fin n, Integrable (fun x => x ^ i.val * x ^ j.val) μ)
    (hOrth : ∀ i j : Fin n, (∫ x, basisEval T i x * basisEval T j x ∂μ) =
      if i = j then h i else 0) :
    T * gram μ n * Tᵀ = diagonal h := by
  ext i j
  rw [← integral_basisEval_mul μ T hInt, hOrth, diagonal_apply]

/-- The moment-matrix correction as the finite sum of Laplace polynomial moments. -/
theorem moment_correction_eq_orthogonal_sum (μ : Measure ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    [Invertible T] (h : Fin n → ℝ) (ξ ζ : ℝ)
    (hNorm : ∀ j, h j ≠ 0)
    (hInt : ∀ i j : Fin n, Integrable (fun x => x ^ i.val * x ^ j.val) μ)
    (hOrth : ∀ i j : Fin n, (∫ x, basisEval T i x * basisEval T j x ∂μ) =
      if i = j then h i else 0)
    (hξ : ∀ i : Fin n, Integrable (fun x => x ^ i.val * Real.exp (ξ * x)) μ)
    (hζ : ∀ i : Fin n, Integrable (fun x => x ^ i.val * Real.exp (ζ * x)) μ) :
    bilinear (gram μ n)⁻¹ (monomialLaplace μ n ξ) (monomialLaplace μ n ζ) =
      ∑ j, basisLaplace μ T ξ j * basisLaplace μ T ζ j / h j := by
  rw [bilinear_inverse_eq_orthogonal_sum _ T h _ _ hNorm (gram_eq_diagonal μ T h hInt hOrth),
    ← basisLaplace_eq_mulVec μ T ξ hξ, ← basisLaplace_eq_mulVec μ T ζ hζ]

end Moments

section Partition

open Spectral

/-- The prefactor left by the homogeneous confluent limit in (2.28). -/
def homogeneousScale (P : Parameters) (n : ℕ) : ℝ :=
  (P.a * P.b) ^ (n * n) / ∏ i : Fin n, ((i.val.factorial : ℕ) : ℝ) ^ 2

theorem homogeneousScale_pos (P : Parameters) (n : ℕ) : 0 < homogeneousScale P n := by
  unfold homogeneousScale
  refine div_pos (pow_pos (mul_pos P.a_pos P.b_pos) _) (Finset.prod_pos ?_)
  intro i _
  exact pow_pos (by exact_mod_cast Nat.factorial_pos i.val) _

/-- The extra row and column factors of the two-shift confluent formula. -/
def shiftScale (P : Parameters) (n : ℕ) (ξ ζ : ℝ) : ℝ :=
  (P.aAt ξ * P.bAt ξ * P.aAt ζ * P.bAt ζ /
    (sine P.regime ξ * sine P.regime ζ)) ^ n

/-- The framed ratio, given the two confluent determinant expressions off the freezing pole. -/
theorem partitionRatio_of_confluent (P : Parameters) {n : ℕ}
    (ξ ζ Zhom Zframed : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (l r : Fin n → ℝ)
    (hDet : G.det ≠ 0)
    (hCorner : P.aAt (ξ + ζ) * P.bAt (ξ + ζ) ≠ 0)
    (hHom : Zhom = homogeneousScale P n * G.det)
    (hFramed : Zframed = homogeneousScale P n * shiftScale P n ξ ζ *
      (P.aAt (ξ + ζ) * P.bAt (ξ + ζ)) * (framed G l r (P.kernel (ξ + ζ))).det) :
    Zframed / Zhom = shiftScale P n ξ ζ *
      (P.c - P.aAt (ξ + ζ) * P.bAt (ξ + ζ) * bilinear G⁻¹ l r) := by
  letI : Invertible G.det := invertibleOfNonzero hDet
  letI : Invertible G := Matrix.invertibleOfDetInvertible G
  have hScale := (homogeneousScale_pos P n).ne'
  have hProd : P.aAt (ξ + ζ) * P.bAt (ξ + ζ) * P.kernel (ξ + ζ) = P.c := by
    unfold Parameters.kernel
    rw [mul_comm, div_mul_cancel₀ _ hCorner]
  calc
    Zframed / Zhom = shiftScale P n ξ ζ *
        ((P.aAt (ξ + ζ) * P.bAt (ξ + ζ)) * (P.kernel (ξ + ζ) - bilinear G⁻¹ l r)) := by
      rw [hFramed, hHom, det_framed]
      field_simp [hScale, hDet]
    _ = _ := by rw [mul_sub, hProd]

/-- Equation (2.32), conditional on the homogeneous and framed confluent expressions. -/
theorem partitionRatio_eq_orthogonal_sum (P : Parameters) {n : ℕ} (ξ ζ Zhom Zframed : ℝ)
    (μ : Measure ℝ) (T : Matrix (Fin n) (Fin n) ℝ) [Invertible T] (h : Fin n → ℝ)
    (hNorm : ∀ j, h j ≠ 0)
    (hInt : ∀ i j : Fin n, Integrable (fun x => x ^ i.val * x ^ j.val) μ)
    (hOrth : ∀ i j : Fin n, (∫ x, basisEval T i x * basisEval T j x ∂μ) =
      if i = j then h i else 0)
    (hξ : ∀ i : Fin n, Integrable (fun x => x ^ i.val * Real.exp (ξ * x)) μ)
    (hζ : ∀ i : Fin n, Integrable (fun x => x ^ i.val * Real.exp (ζ * x)) μ)
    (hCorner : P.aAt (ξ + ζ) * P.bAt (ξ + ζ) ≠ 0)
    (hHom : Zhom = homogeneousScale P n * (gram μ n).det)
    (hFramed : Zframed = homogeneousScale P n * shiftScale P n ξ ζ *
      (P.aAt (ξ + ζ) * P.bAt (ξ + ζ)) *
      (framed (gram μ n) (monomialLaplace μ n ξ) (monomialLaplace μ n ζ)
        (P.kernel (ξ + ζ))).det) :
    Zframed / Zhom = shiftScale P n ξ ζ *
      (P.c - P.aAt (ξ + ζ) * P.bAt (ξ + ζ) *
        ∑ j, basisLaplace μ T ξ j * basisLaplace μ T ζ j / h j) := by
  have hG := det_ne_zero_of_orthogonal_basis _ T h hNorm (gram_eq_diagonal μ T h hInt hOrth)
  rw [partitionRatio_of_confluent P ξ ζ Zhom Zframed _ _ _ hG hCorner hHom hFramed,
    moment_correction_eq_orthogonal_sum μ T h ξ ζ hNorm hInt hOrth hξ hζ]

def poleFactor (P : Parameters) (δ : ℝ) : ℝ :=
  sine P.regime δ * sine P.regime (P.gammaMinus + P.gammaPlus + δ) / P.c

theorem corner_eq_neg_poleFactor (P : Parameters) (ξ ζ : ℝ) :
    P.aAt (ξ + ζ) * P.bAt (ξ + ζ) =
      -P.c * poleFactor P (ξ + ζ - P.gammaMinus) := by
  have ha : P.gammaMinus - (ξ + ζ) = -(ξ + ζ - P.gammaMinus) := by ring
  have hb : P.gammaMinus + P.gammaPlus + (ξ + ζ - P.gammaMinus) =
      P.gammaPlus + (ξ + ζ) := by ring
  unfold Parameters.aAt Parameters.bAt poleFactor
  rw [ha, hb, sine_neg]
  field_simp [P.c_pos.ne']

/-- The normalized partition ratio in the first form of (2.33). -/
theorem normalizedPartitionRatio_eq_poleFactor (P : Parameters) (n : ℕ) (ξ ζ Zhom Zframed S : ℝ)
    (hHom : Zhom ≠ 0) (hξ : P.bAt ξ ≠ 0) (hζ : P.bAt ζ ≠ 0)
    (hRatio : Zframed / Zhom = shiftScale P n ξ ζ *
      (P.c - P.aAt (ξ + ζ) * P.bAt (ξ + ζ) * S)) :
    Zframed / (P.c * (P.bAt ξ * P.bAt ζ) ^ n * Zhom) =
      (P.aAt ξ * P.aAt ζ / (sine P.regime ξ * sine P.regime ζ)) ^ n *
        (1 + poleFactor P (ξ + ζ - P.gammaMinus) * S) := by
  have hScale : shiftScale P n ξ ζ =
      (P.aAt ξ * P.aAt ζ / (sine P.regime ξ * sine P.regime ζ)) ^ n *
        (P.bAt ξ * P.bAt ζ) ^ n := by
    unfold shiftScale
    rw [← mul_pow]
    congr 1
    ring
  calc
    Zframed / (P.c * (P.bAt ξ * P.bAt ζ) ^ n * Zhom) =
        (Zframed / Zhom) / (P.c * (P.bAt ξ * P.bAt ζ) ^ n) := by
      field_simp [P.c_pos.ne', hHom, hξ, hζ]
    _ = _ := by
      rw [hRatio, hScale, corner_eq_neg_poleFactor]
      field_simp [P.c_pos.ne', hξ, hζ]
      ring

/-- The second form of (2.33), where the uncancelled kernel is finite. -/
theorem poleFactor_eq_kernel_expression (P : Parameters) (ξ ζ S : ℝ)
    (hCorner : P.aAt (ξ + ζ) * P.bAt (ξ + ζ) ≠ 0) :
    1 + poleFactor P (ξ + ζ - P.gammaMinus) * S =
      -poleFactor P (ξ + ζ - P.gammaMinus) * (P.kernel (ξ + ζ) - S) := by
  have hd : poleFactor P (ξ + ζ - P.gammaMinus) ≠ 0 := by
    intro hz
    apply hCorner
    rw [corner_eq_neg_poleFactor, hz, mul_zero]
  unfold Parameters.kernel
  rw [corner_eq_neg_poleFactor]
  field_simp [P.c_pos.ne', hd]
  ring

/-- The single-row confluent prefactor divided by the homogeneous one. -/
def singleShiftScale (P : Parameters) (n : ℕ) (ξ : ℝ) : ℝ :=
  ((P.aAt ξ / P.a) * (P.bAt ξ / P.b)) ^ (n + 1) * (n.factorial : ℝ) /
    sine P.regime ξ ^ n

/-- Equation (2.34), given the one-row and homogeneous confluent expressions. -/
theorem boundaryMoment_eq_orthogonal_laplace (P : Parameters) {n : ℕ} (ξ : ℝ)
    (hStrip : ξ ∈ Set.Ioo (-P.gammaPlus) P.gammaMinus)
    (μ : Measure ℝ) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) [Invertible T]
    (h : Fin (n + 1) → ℝ)
    (hNorm : ∀ j, h j ≠ 0)
    (hInt : ∀ i j : Fin (n + 1), Integrable (fun x => x ^ i.val * x ^ j.val) μ)
    (hOrth : ∀ i j : Fin (n + 1), (∫ x, basisEval T i x * basisEval T j x ∂μ) =
      if i = j then h i else 0)
    (hMonic : ∀ j, T j (Fin.last n) = if j = Fin.last n then 1 else 0)
    (hξ : ∀ i : Fin (n + 1), Integrable (fun x => x ^ i.val * Real.exp (ξ * x)) μ)
    (hHom : Configuration.partition (n + 1) P.weights =
      homogeneousScale P (n + 1) * (gram μ (n + 1)).det)
    (hShift : BoundaryTransform.bottomShiftPartition P n ξ hStrip =
      homogeneousScale P (n + 1) * singleShiftScale P n ξ *
        ((gram μ (n + 1)).updateRow (Fin.last n) (monomialLaplace μ (n + 1) ξ)).det) :
    BoundaryTransform.boundaryMoment P.weights n (P.tilt ξ) =
      (n.factorial : ℝ) / h (Fin.last n) * (P.bAt ξ / P.b) ^ (n + 2) /
        sine P.regime ξ ^ n * basisLaplace μ T ξ (Fin.last n) := by
  let G := gram μ (n + 1)
  let A := P.aAt ξ / P.a
  let B := P.bAt ξ / P.b
  let L := basisLaplace μ T ξ (Fin.last n)
  let H := h (Fin.last n)
  have hDiag := gram_eq_diagonal μ T h hInt hOrth
  have hG : G.det ≠ 0 := det_ne_zero_of_orthogonal_basis G T h hNorm hDiag
  have hDet :
      (G.updateRow (Fin.last n) (monomialLaplace μ (n + 1) ξ)).det = G.det * (L / H) := by
    rw [det_single_border G T h _ _ hNorm hDiag hMonic, ← basisLaplace_eq_mulVec μ T ξ hξ]
  have hRatio :
      BoundaryTransform.bottomShiftPartition P n ξ hStrip / Configuration.partition (n + 1) P.weights =
        singleShiftScale P n ξ * (L / H) := by
    have hScale := (homogeneousScale_pos P (n + 1)).ne'
    rw [hShift, hHom]
    change (homogeneousScale P (n + 1) * singleShiftScale P n ξ *
      (G.updateRow (Fin.last n) (monomialLaplace μ (n + 1) ξ)).det) /
      (homogeneousScale P (n + 1) * G.det) = _
    rw [hDet]
    field_simp [hScale, hG]
  have hMoment := BoundaryTransform.bottomShiftPartition_eq_boundaryMoment P n ξ hStrip
  rw [hRatio] at hMoment
  have hA : 0 < A := div_pos (P.aAt_pos hStrip) P.a_pos
  have hB : 0 < B := div_pos (P.bAt_pos hStrip) P.b_pos
  have hbInv : P.b / P.bAt ξ = B⁻¹ := by simp [B, inv_div]
  have hPower : B⁻¹ * B ^ (n + 2) = B ^ (n + 1) := by
    rw [pow_succ B (n + 1), mul_comm (B ^ (n + 1)) B, ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]
  rw [hbInv] at hMoment
  change singleShiftScale P n ξ * (L / H) =
    B⁻¹ * A ^ (n + 1) * BoundaryTransform.boundaryMoment P.weights n (P.tilt ξ) at hMoment
  have hAlgebra : singleShiftScale P n ξ * (L / H) =
    B⁻¹ * A ^ (n + 1) * ((n.factorial : ℝ) / H * B ^ (n + 2) / sine P.regime ξ ^ n * L) := by
    unfold singleShiftScale
    change (A * B) ^ (n + 1) * (n.factorial : ℝ) / sine P.regime ξ ^ n * (L / H) = _
    calc
      _ = A ^ (n + 1) * (B⁻¹ * B ^ (n + 2)) * ((n.factorial : ℝ) / H / sine P.regime ξ ^ n) * L := by
        rw [mul_pow, hPower]
        ring
      _ = _ := by ring
  rw [hAlgebra] at hMoment
  exact (mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hB.ne') (pow_ne_zero _ hA.ne')) hMoment).symm

end Partition

end

end SixVertexJams.FramedHankel
