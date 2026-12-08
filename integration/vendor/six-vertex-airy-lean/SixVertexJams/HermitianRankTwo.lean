import SixVertexJams.HermitianEigenvalueContinuity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A single Hermitian matrix coordinate and its two moving eigenvalues
-/

namespace SixVertexJams.Dyson

open Matrix Complex Polynomial
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The Hermitian block affected by one off-diagonal coordinate. -/
def hermitianTwoBlock (a b : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), z; conj z, (b : ℂ)]

theorem isHermitian_hermitianTwoBlock (a b : ℝ) (z : ℂ) :
    (hermitianTwoBlock a b z).IsHermitian := by
  apply IsHermitian.ext_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hermitianTwoBlock]

theorem charpoly_hermitianTwoBlock (a b : ℝ) (z : ℂ) :
    (hermitianTwoBlock a b z).charpoly =
      (X - C (a : ℂ)) * (X - C (b : ℂ)) - C (Complex.normSq z : ℂ) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.charmatrix_apply_ne _ _ _ (by decide),
    neg_mul_neg, ← map_mul]
  change (X - C (a : ℂ)) * (X - C (b : ℂ)) - C (z * conj z) = _
  rw [Complex.mul_conj]

private def twoBlockMidpoint (a b : ℝ) : ℝ := (a + b) / 2

private def twoBlockRadius (a b : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (((b - a) / 2) ^ 2 + Complex.normSq z)

def lowerTwoBlockRoot (a b : ℝ) (z : ℂ) : ℝ := twoBlockMidpoint a b - twoBlockRadius a b z

def upperTwoBlockRoot (a b : ℝ) (z : ℂ) : ℝ := twoBlockMidpoint a b + twoBlockRadius a b z

theorem charpoly_hermitianTwoBlock_factor (a b : ℝ) (z : ℂ) :
    (hermitianTwoBlock a b z).charpoly =
      (X - C (lowerTwoBlockRoot a b z : ℂ)) * (X - C (upperTwoBlockRoot a b z : ℂ)) := by
  rw [charpoly_hermitianTwoBlock]
  have hR : (twoBlockRadius a b z) ^ 2 = ((b - a) / 2) ^ 2 + Complex.normSq z :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  have hS : lowerTwoBlockRoot a b z + upperTwoBlockRoot a b z = a + b := by
    unfold lowerTwoBlockRoot upperTwoBlockRoot twoBlockMidpoint
    ring
  have hP : lowerTwoBlockRoot a b z * upperTwoBlockRoot a b z = a * b - Complex.normSq z := by
    unfold lowerTwoBlockRoot upperTwoBlockRoot twoBlockMidpoint
    nlinarith only [hR]
  have hS' : C (lowerTwoBlockRoot a b z : ℂ) + C (upperTwoBlockRoot a b z : ℂ) =
      C (a : ℂ) + C (b : ℂ) := by
    rw [← map_add, ← map_add, ← Complex.ofReal_add, ← Complex.ofReal_add, hS]
  have hP' : C (lowerTwoBlockRoot a b z : ℂ) * C (upperTwoBlockRoot a b z : ℂ) =
      C (a : ℂ) * C (b : ℂ) - C (Complex.normSq z : ℂ) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, hP]
  calc
    _ = X * X - X * (C (a : ℂ) + C (b : ℂ)) +
        (C (a : ℂ) * C (b : ℂ) - C (Complex.normSq z : ℂ)) := by ring
    _ = _ := by rw [← hS', ← hP']; ring

/-- Embed the moving two-by-two block along any two coordinates of a
diagonal matrix. The remaining coordinates stay independent and diagonal. -/
def hermitianCoordinatePerturbation {ι κ : Type*} [DecidableEq κ]
    (e : Fin 2 ⊕ κ ≃ ι) (x : ι → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  reindex e e (fromBlocks
    (hermitianTwoBlock (x (e (.inl 0))) (x (e (.inl 1))) z)
    0 0 (diagonal (fun i => (x (e (.inr i)) : ℂ))))

theorem isHermitian_hermitianCoordinatePerturbation {ι κ : Type*} [DecidableEq κ]
    (e : Fin 2 ⊕ κ ≃ ι) (x : ι → ℝ) (z : ℂ) :
    (hermitianCoordinatePerturbation e x z).IsHermitian := by
  apply IsHermitian.submatrix _ e.symm
  apply IsHermitian.fromBlocks (isHermitian_hermitianTwoBlock _ _ _)
  · exact conjTranspose_zero
  · exact isHermitian_diagonal_iff.mpr (fun i => by simp [IsSelfAdjoint])

theorem charpoly_hermitianCoordinatePerturbation {ι κ : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ]
    (e : Fin 2 ⊕ κ ≃ ι) (x : ι → ℝ) (z : ℂ) :
    (hermitianCoordinatePerturbation e x z).charpoly =
      (X - C (lowerTwoBlockRoot (x (e (.inl 0))) (x (e (.inl 1))) z : ℂ)) *
      (X - C (upperTwoBlockRoot (x (e (.inl 0))) (x (e (.inl 1))) z : ℂ)) *
      ∏ i : κ, (X - C (x (e (.inr i)) : ℂ)) := by
  rw [hermitianCoordinatePerturbation, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_hermitianTwoBlock_factor, Matrix.charpoly_diagonal]

/-- Radius of the two moving roots when a real or imaginary matrix coordinate is
normalized to have Euclidean norm one for the trace-square form. -/
def normalizedTwoBlockRadius (d h : ℝ) : ℝ :=
  Real.sqrt ((d / 2) ^ 2 + h ^ 2 / 2)

theorem lowerTwoBlockRoot_realCoordinate (a b h : ℝ) :
    lowerTwoBlockRoot a b ((h : ℂ) / (Real.sqrt 2 : ℝ)) =
      (a + b) / 2 - normalizedTwoBlockRadius (b - a) h := by
  unfold lowerTwoBlockRoot twoBlockMidpoint twoBlockRadius normalizedTwoBlockRadius
  rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_ofReal,
    ← pow_two (Real.sqrt 2), Real.sq_sqrt (by norm_num), pow_two h]

theorem upperTwoBlockRoot_realCoordinate (a b h : ℝ) :
    upperTwoBlockRoot a b ((h : ℂ) / (Real.sqrt 2 : ℝ)) =
      (a + b) / 2 + normalizedTwoBlockRadius (b - a) h := by
  unfold upperTwoBlockRoot twoBlockMidpoint twoBlockRadius normalizedTwoBlockRadius
  rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_ofReal,
    ← pow_two (Real.sqrt 2), Real.sq_sqrt (by norm_num), pow_two h]

theorem lowerTwoBlockRoot_imaginaryCoordinate (a b h : ℝ) :
    lowerTwoBlockRoot a b ((h : ℂ) * Complex.I / (Real.sqrt 2 : ℝ)) =
      (a + b) / 2 - normalizedTwoBlockRadius (b - a) h := by
  unfold lowerTwoBlockRoot twoBlockMidpoint twoBlockRadius normalizedTwoBlockRadius
  rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_I, mul_one,
    Complex.normSq_ofReal, Complex.normSq_ofReal,
    ← pow_two (Real.sqrt 2), Real.sq_sqrt (by norm_num), pow_two h]

theorem upperTwoBlockRoot_imaginaryCoordinate (a b h : ℝ) :
    upperTwoBlockRoot a b ((h : ℂ) * Complex.I / (Real.sqrt 2 : ℝ)) =
      (a + b) / 2 + normalizedTwoBlockRadius (b - a) h := by
  unfold upperTwoBlockRoot twoBlockMidpoint twoBlockRadius normalizedTwoBlockRadius
  rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_I, mul_one,
    Complex.normSq_ofReal, Complex.normSq_ofReal,
    ← pow_two (Real.sqrt 2), Real.sq_sqrt (by norm_num), pow_two h]

theorem normalizedTwoBlockRadius_zero {d : ℝ} (hd : 0 < d) :
    normalizedTwoBlockRadius d 0 = d / 2 := by
  unfold normalizedTwoBlockRadius
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
  exact Real.sqrt_sq (by positivity)

theorem hasDerivAt_normalizedTwoBlockRadius {d : ℝ} (hd : 0 < d) (h : ℝ) :
    HasDerivAt (normalizedTwoBlockRadius d) (h / (2 * normalizedTwoBlockRadius d h)) h := by
  let f (u : ℝ) := (d / 2) ^ 2 + u ^ 2 / 2
  have hf : HasDerivAt f h h := by
    have hPow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * h) h := by
      simpa only [Pi.pow_apply, show 2 - 1 = 1 by decide, pow_one, Nat.cast_ofNat, id_eq, mul_one] using! (hasDerivAt_id h).pow 2
    have hDiv := (hPow.div_const 2).const_add ((d / 2) ^ 2)
    rw [show (2 * h) / 2 = h by ring] at hDiv
    exact hDiv
  have hPos : 0 < f h := by unfold f; positivity
  convert (Real.hasDerivAt_sqrt hPos.ne').comp h hf using 1
  · rfl
  · unfold normalizedTwoBlockRadius f; ring

/-- The second radial derivative of the upper moving eigenvalue is the
reciprocal of the original eigenvalue gap. -/
theorem hasDerivAt_deriv_normalizedTwoBlockRadius_zero {d : ℝ} (hd : 0 < d) :
    HasDerivAt (deriv (normalizedTwoBlockRadius d)) d⁻¹ 0 := by
  have hF : deriv (normalizedTwoBlockRadius d) =
      fun h => h / (2 * normalizedTwoBlockRadius d h) :=
    funext fun h => (hasDerivAt_normalizedTwoBlockRadius hd h).deriv
  rw [hF]
  have hden : 2 * normalizedTwoBlockRadius d 0 ≠ 0 := by
    rw [normalizedTwoBlockRadius_zero hd]
    positivity
  have h := (hasDerivAt_id (0 : ℝ)).div
    ((hasDerivAt_normalizedTwoBlockRadius hd 0).const_mul 2) hden
  convert h using 1
  · rfl
  · rw [normalizedTwoBlockRadius_zero hd]; simp [id_eq]; field_simp [hd.ne']

end

end SixVertexJams.Dyson
