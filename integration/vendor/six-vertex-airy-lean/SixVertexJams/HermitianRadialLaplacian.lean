import SixVertexJams.HermitianRealCoordinates

/-!
# Radial Laplacian at a diagonal Hermitian matrix
-/

namespace SixVertexJams.Dyson

open Set Filter Matrix Polynomial
open scoped BigOperators Topology

noncomputable section

/-- Sum of pure second derivatives in the chosen Euclidean coordinates. -/
def realCoordinateLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, deriv (deriv (fun h => F (varyRealCoordinate x i h))) 0

def hermitianSpectralFunction {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (z : HermitianCoordinate n → ℝ) : ℝ :=
  f (finiteIncreasingEigenvalues (hermitianOfCoordinates z))

private theorem eventually_strictMono_varyRealCoordinate {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) (i : Fin n) :
    ∀ᶠ h in 𝓝 (0 : ℝ), StrictMono (varyRealCoordinate x i h) := by
  have hc : Continuous (varyRealCoordinate x i) := by
    apply continuous_pi
    intro j
    unfold varyRealCoordinate
    by_cases hj : j = i
    · simp [hj]
      fun_prop
    · simpa [hj] using (continuous_const (y := x j) : Continuous (fun _ : ℝ => x j))
  apply (hc.tendsto 0).eventually
  have h₀ : varyRealCoordinate x i 0 = x := by
    funext j
    simp [varyRealCoordinate]
  rw [h₀]
  exact (isOpen_strictChamber n).mem_nhds hx

theorem diagonal_secondDeriv_hermitianSpectralFunction {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : StrictMono x) (i : Fin n) :
    deriv (deriv (fun h => hermitianSpectralFunction f
      (varyRealCoordinate (diagonalHermitianCoordinates x) (.inl i) h))) 0 =
      deriv (deriv (fun h => f (varyRealCoordinate x i h))) 0 := by
  have hE : (fun h => hermitianSpectralFunction f
      (varyRealCoordinate (diagonalHermitianCoordinates x) (.inl i) h)) =ᶠ[𝓝 (0 : ℝ)]
        (fun h => f (varyRealCoordinate x i h)) := by
    filter_upwards [eventually_strictMono_varyRealCoordinate hx i] with h hh
    unfold hermitianSpectralFunction
    congr 1
    symm
    apply finiteIncreasingEigenvalues_eq_of_prod_eq _ _ hh.monotone
    rw [hermitianOfCoordinates_vary_diagonal, Matrix.charpoly_diagonal]
  exact hE.deriv.deriv_eq

theorem offDiagonal_secondDeriv_hermitianSpectralFunction {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    {x : Fin n → ℝ} (hx : StrictMono x) (ij : UpperPair n) (imaginary : Bool) :
    deriv (deriv (fun h => hermitianSpectralFunction f
      (varyRealCoordinate (diagonalHermitianCoordinates x) (.inr (ij, imaginary)) h))) 0 =
    fderiv ℝ f x ((x ij.val.2 - x ij.val.1)⁻¹ • rootPairStep ij.val.1 ij.val.2) := by
  let e := eigenPairIndexEquiv ij.val.1 ij.val.2 ij.property.ne
  have he : e (.inl 0) < e (.inl 1) := ij.property
  have hE : (fun h => hermitianSpectralFunction f
      (varyRealCoordinate (diagonalHermitianCoordinates x) (.inr (ij, imaginary)) h)) =
      f ∘ hermitianCoordinateSpectralCurve e x imaginary := by
    funext h
    change f (finiteIncreasingEigenvalues (hermitianOfCoordinates
      (varyRealCoordinate (diagonalHermitianCoordinates x) (.inr (ij, imaginary)) h))) =
        f (hermitianCoordinateSpectralCurve e x imaginary h)
    unfold hermitianCoordinateSpectralCurve
    congr 2
    exact Subtype.ext (hermitianOfCoordinates_vary_offDiagonal x ij imaginary h)
  rw [hE]
  exact (hasDerivAt_deriv_comp_hermitianCoordinateSpectralCurve_zero e f hf x hx he imaginary).deriv

/-- The Euclidean Hermitian Laplacian of a function of the ordered eigenvalues
is its vector Laplacian plus the exact pairwise radial correction. -/
theorem realCoordinateLaplacian_hermitianSpectralFunction {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) {x : Fin n → ℝ} (hx : StrictMono x) :
    realCoordinateLaplacian (hermitianSpectralFunction f) (diagonalHermitianCoordinates x) =
      realCoordinateLaplacian f x + 2 * ∑ ij : UpperPair n,
        fderiv ℝ f x ((x ij.val.2 - x ij.val.1)⁻¹ • rootPairStep ij.val.1 ij.val.2) := by
  unfold realCoordinateLaplacian
  rw [Fintype.sum_sum_type]
  simp_rw [diagonal_secondDeriv_hermitianSpectralFunction f hx]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ij _
  simp_rw [offDiagonal_secondDeriv_hermitianSpectralFunction f hf hx]
  simp [two_mul]

end

end SixVertexJams.Dyson
