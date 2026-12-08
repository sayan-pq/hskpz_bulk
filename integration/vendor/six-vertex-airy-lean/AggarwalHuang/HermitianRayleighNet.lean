import AggarwalHuang.SphereNet
import SixVertexJams.HermitianBrownianBridge
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Hermitian operator bounds from a finite Rayleigh net
-/

namespace AggarwalHuang

open Matrix Set Metric MeasureTheory SixVertexJams.Dyson
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

noncomputable section

/-- The real Rayleigh quadratic form of a Hermitian matrix. -/
def hermitianRayleighValue {n : ℕ} (A : HermitianMatrix (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (dotProduct (star ⇑v) (A.val *ᵥ ⇑v)).re

theorem hermitianRayleighValue_eq_inner {n : ℕ} (A : HermitianMatrix (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) :
    hermitianRayleighValue A v = (⟪v, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val v⟫_ℂ).re := by
  unfold hermitianRayleighValue
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, dotProduct_comm]

private theorem opNorm_diagonal_le {n : ℕ} {z : Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖diagonal z‖ ≤ R := by
  rw [cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _)), mul_pow]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (diagonal z) v : EuclideanSpace ℂ (Fin n)) i‖^2 ≤ R^2 * ‖v i‖^2
  have h : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (diagonal z) v : EuclideanSpace ℂ (Fin n)) i = z i * v i := by
    change (WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (diagonal z) v)) i = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  rw [h, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz i) _) (sq_nonneg _)

theorem hermitian_opNorm_le_of_eigenvalues {n : ℕ} (A : HermitianMatrix (Fin n))
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, |A.property.eigenvalues i| ≤ R) :
    ‖A.val‖ ≤ R := by
  let U := A.property.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ A.property.eigenvalues : Fin n → ℂ)
  rw [A.property.spectral_theorem]
  change ‖(U : Matrix (Fin n) (Fin n) ℂ) * D * (↑(star U) : Matrix (Fin n) (Fin n) ℂ)‖ ≤ R
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  apply opNorm_diagonal_le hR
  intro i
  simpa only [Function.comp_apply, RCLike.norm_ofReal, Real.norm_eq_abs] using h i

theorem hermitianRayleighValue_eigenvector {n : ℕ} (A : HermitianMatrix (Fin n))
    (i : Fin n) :
    hermitianRayleighValue A (A.property.eigenvectorBasis i) = A.property.eigenvalues i :=
  (A.property.eigenvalues_eq i).symm

private theorem abs_re_inner_le (u v : EuclideanSpace ℂ (Fin n)) :
    |(⟪u, v⟫_ℂ).re| ≤ ‖u‖ * ‖v‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The difference of Rayleigh forms at two unit vectors is controlled by
their distance times twice the operator norm. -/
theorem hermitianRayleighValue_abs_sub_le {n : ℕ} (A : HermitianMatrix (Fin n))
    {v w : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |hermitianRayleighValue A v - hermitianRayleighValue A w| ≤ 2 * dist v w * ‖A.val‖ := by
  let D := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val
  have hD : ‖D‖ = ‖A.val‖ := rfl
  have he :
      ⟪v, D v⟫_ℂ - ⟪w, D w⟫_ℂ = ⟪v-w, D v⟫_ℂ + ⟪w, D (v-w)⟫_ℂ := by
    simp only [inner_sub_left, map_sub, inner_sub_right]
    ring
  have h₁ := D.le_opNorm v
  have h₂ := D.le_opNorm (v-w)
  rw [hv, mul_one, hD] at h₁
  rw [hD] at h₂
  rw [hermitianRayleighValue_eq_inner, hermitianRayleighValue_eq_inner, ← Complex.sub_re]
  change |(⟪v, D v⟫_ℂ - ⟪w, D w⟫_ℂ).re| ≤ _
  rw [he, Complex.add_re, dist_eq_norm]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_re_inner_le _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
    ((abs_re_inner_le _ _).trans (by simpa only [hw, one_mul] using h₂))).trans_eq (by ring))

/-- If a net covers the unit sphere, any eigenvalue outside a spectral
radius R produces a Rayleigh value of magnitude above `(1-2δ)*R` on the
net. -/
theorem exists_rayleigh_exceeds_of_eigenvalue_exceeds {n : ℕ} (A : HermitianMatrix (Fin n))
    {δ R : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1/2)
    {F : Finset (EuclideanSpace ℂ (Fin n))}
    (hUnit : ∀ v ∈ F, ‖v‖ = 1)
    (hCover : ∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 → ∃ v ∈ F, dist u v < δ)
    (hBig : ∃ j : Fin n, R < |A.property.eigenvalues j|) :
    ∃ v ∈ F, (1-2*δ)*R < |hermitianRayleighValue A v| := by
  classical
  obtain ⟨j, hj⟩ := hBig
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |A.property.eigenvalues i|) hne
  let B := |A.property.eigenvalues i|
  let u := A.property.eigenvectorBasis i
  have hU : ‖u‖ = 1 := A.property.eigenvectorBasis.orthonormal.1 i
  obtain ⟨v, hv, huv⟩ := hCover u hU
  have hD : ‖A.val‖ ≤ B :=
    hermitian_opNorm_le_of_eigenvalues A (abs_nonneg _) (fun k => hi k (Finset.mem_univ _))
  have hRuv : |hermitianRayleighValue A u - hermitianRayleighValue A v| ≤ 2*δ*B := by
    apply (hermitianRayleighValue_abs_sub_le A hU (hUnit v hv)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left huv.le (by norm_num)) hD (norm_nonneg _)
      (mul_nonneg (by norm_num) hδ)
  have hB : R < B := hj.trans_le (hi _ (Finset.mem_univ _))
  have hα : 0 < 1-2*δ := by linarith only [hδ']
  have h := abs_add_le (hermitianRayleighValue A u-hermitianRayleighValue A v)
    (hermitianRayleighValue A v)
  rw [sub_add_cancel] at h
  have h' : B ≤ |hermitianRayleighValue A u - hermitianRayleighValue A v| +
      |hermitianRayleighValue A v| := calc
    _ = |hermitianRayleighValue A u| := congrArg abs (hermitianRayleighValue_eigenvector A i).symm
    _ ≤ _ := h
  refine ⟨v,hv,(mul_lt_mul_of_pos_left hB hα).trans_le ?_⟩
  nlinarith only [h',hRuv]

end

end AggarwalHuang
