import AggarwalHuang.HermitianRectangularTest
import SixVertexJams.HermitianDysonTransition

/-!
# A weighted Rayleigh criterion for preserving the bottom eigenvalue
-/

namespace AggarwalHuang

open Matrix MeasureTheory SixVertexJams.Dyson SixVertexJams.Brownian
open scoped InnerProductSpace

noncomputable section

variable {n : ℕ}

def dysonGaussianSample (x : Fin n → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (HermitianCoordinate n)) : Fin n → ℝ :=
  finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x + Real.sqrt τ • ⇑z))

theorem measurable_dysonGaussianSample (x : Fin n → ℝ) (τ : ℝ) :
    Measurable (dysonGaussianSample x τ) := by
  have hZ : Continuous (WithLp.ofLp : EuclideanSpace ℝ (HermitianCoordinate n) →
      (HermitianCoordinate n → ℝ)) := (PiLp.continuous_ofLp _ _)
  have hA : Continuous (fun z : EuclideanSpace ℝ (HermitianCoordinate n) =>
      diagonalHermitianCoordinates x + Real.sqrt τ • (WithLp.ofLp z)) :=
    continuous_const.add (hZ.const_smul (Real.sqrt τ))
  exact (continuous_finiteIncreasingEigenvalues.comp
    (continuous_hermitianOfCoordinates.comp hA)).measurable

theorem map_dysonGaussianSample (x : closedChamber n) {τ : ℝ} (hτ : 0 < τ) :
    (standardGaussianEuclidean (HermitianCoordinate n)).map (dysonGaussianSample x.val τ) =
      dysonMotionMeasure τ x := by
  let h (z : HermitianCoordinate n → ℝ) :=
    diagonalHermitianCoordinates x.val + Real.sqrt τ • z
  let ev (z : HermitianCoordinate n → ℝ) := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  have hh : Measurable h := by
    have hC : Continuous h := by
      unfold h
      exact continuous_const.add (continuous_id.const_smul (Real.sqrt τ))
    exact hC.measurable
  have he : Measurable ev := (continuous_finiteIncreasingEigenvalues.comp
    continuous_hermitianOfCoordinates).measurable
  have hTo : Measurable (WithLp.toLp 2 : (HermitianCoordinate n → ℝ) →
      EuclideanSpace ℝ (HermitianCoordinate n)) := WithLp.measurable_toLp 2 _
  unfold standardGaussianEuclidean
  rw [Measure.map_map (measurable_dysonGaussianSample _ _) hTo]
  change (standardGaussianVectorMeasure _).map (ev ∘ h) = _
  have hM : (standardGaussianVectorMeasure _).map h =
      Measure.pi (fun i => ProbabilityTheory.gaussianReal (diagonalHermitianCoordinates x.val i) τ.toNNReal) :=
    standardGaussianVectorMeasure_map_affine (diagonalHermitianCoordinates x.val) hτ.le
  rw [← Measure.map_map he hh,hM]
  exact hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure hτ x

private theorem eigenvalue_eq_real_inner (A : HermitianMatrix (Fin n)) (i : Fin n) :
    let u := A.property.eigenvectorBasis i
    A.property.eigenvalues i = (⟪u,euclideanMatrixOperator A.val u⟫_ℂ).re := by
  intro u
  rw [A.property.eigenvalues_eq,EuclideanSpace.inner_eq_star_dotProduct]
  have hOp : (euclideanMatrixOperator A.val u).ofLp = A.val *ᵥ ⇑u := rfl
  rw [hOp,dotProduct_comm]
  rfl

private theorem inner_shifted_hermitian (x : Fin n → ℝ) (s : ℝ)
    (z : HermitianCoordinate n → ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    (⟪u,euclideanMatrixOperator
      (hermitianOfCoordinates (diagonalHermitianCoordinates x+s • z)).val u⟫_ℂ).re =
      (∑ i, x i*‖u i‖^2)+s*(⟪u,euclideanMatrixOperator (hermitianOfCoordinates z).val u⟫_ℂ).re := by
  simp only [hermitianOfCoordinates_add,hermitianOfCoordinates_smul,hermitianOfCoordinates_diagonal,
    inner_euclideanMatrixOperator,Matrix.add_apply,Matrix.smul_apply,mul_add,add_mul,
    Finset.sum_add_distrib,Complex.add_re]
  congr 1
  · simp only [Matrix.diagonal_apply,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show star (u i)*(x i:ℂ)*u i = (x i:ℂ)*(u i*star (u i)) by ring]
    have hStar : star (u i) = starRingEnd ℂ (u i) := rfl
    rw [hStar,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]
  · have hF (i j : Fin n) :
        star (u i)*(s • (hermitianOfCoordinates z).val i j)*u j =
          (s:ℂ)*(star (u i)*(hermitianOfCoordinates z).val i j*u j) := by
        rw [Complex.real_smul]
        ring
    simp_rw [hF,← Finset.mul_sum]
    rw [← Complex.real_smul,Complex.smul_re,smul_eq_mul]

private theorem norm_weightedEigenvector_sq {x : Fin n → ℝ} {η : ℝ}
    (hη : 0 < η) (hx : ∀ i, 0 ≤ x i) (u : EuclideanSpace ℂ (Fin n)) :
    let d : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
      (fun j => (Real.sqrt (η+x j):ℂ)*u j)
    ‖d‖^2 = η*‖u‖^2+∑ i, x i*‖u i‖^2 := by
  intro d
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ‖(Real.sqrt (η+x j):ℂ)*u j‖^2 = η*‖u j‖^2+x j*‖u j‖^2
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (add_nonneg hη.le (hx _)),add_mul]

/-- Controlling all unit-vector forms of the diagonally weighted noise
bounds every eigenvalue of the perturbed diagonal matrix from below. -/
theorem dysonGaussianSample_gt_neg_of_weightedBound
    {x : Fin n → ℝ} {τ η B : ℝ} (hη : 0 < η) (hx : ∀ i, 0 ≤ x i)
    (hB : Real.sqrt τ*B < 1) (z : EuclideanSpace ℝ (HermitianCoordinate n))
    (hNorm : ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ ≤ 1 →
      let av : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
        (fun j => (((Real.sqrt (η+x j))⁻¹:ℝ):ℂ)*v j)
      ‖⟪av,euclideanMatrixOperator (hermitianOfCoordinates z).val av⟫_ℂ‖ ≤ B)
    (i : Fin n) : -η < dysonGaussianSample x τ z i := by
  let A := hermitianOfCoordinates (diagonalHermitianCoordinates x+Real.sqrt τ • ⇑z)
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) :
      Fin (Fintype.card (Fin n)) ≃ Fin n)
    ((finCongr (Fintype.card_fin n)).symm i).rev
  let u := A.property.eigenvectorBasis j
  have hu : ‖u‖ = 1 := A.property.eigenvectorBasis.orthonormal.1 j
  have hEig : dysonGaussianSample x τ z i = A.property.eigenvalues j := by
    simp only [dysonGaussianSample,finiteIncreasingEigenvalues,increasingEigenvalues,
      sortedEigenvalues,Matrix.IsHermitian.eigenvalues,A,j,Equiv.symm_apply_apply]
  let d : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => (Real.sqrt (η+x j):ℂ)*u j)
  let q := ‖d‖
  have hq2 : q^2 = η+∑ i, x i*‖u i‖^2 := by
    simpa only [hu,one_pow,mul_one] using norm_weightedEigenvector_sq hη hx u
  have hqpos : 0 < q := by
    have hq₀ : 0 ≤ q := norm_nonneg _
    have hSum : 0 ≤ ∑ i, x i*‖u i‖^2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (sq_nonneg _))
    by_contra! h
    have hq0 := h.antisymm hq₀
    nlinarith only [hq2,hq0,hη,hSum]
  let v : EuclideanSpace ℂ (Fin n) := ((q:ℂ)⁻¹) • d
  have hv : ‖v‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hqpos.le,inv_mul_cancel₀ hqpos.ne']
  let av : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
    (fun j => (((Real.sqrt (η+x j))⁻¹:ℝ):ℂ)*v j)
  have hAv : u = (q:ℂ) • av := by
    ext k
    have hsk : (Real.sqrt (η+x k):ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg hη (hx k))).ne'
    have hqk : (q:ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
    change u k = (q:ℂ)*((((Real.sqrt (η+x k))⁻¹:ℝ):ℂ)*
      ((q:ℂ)⁻¹*((Real.sqrt (η+x k):ℂ)*u k)))
    rw [Complex.ofReal_inv]
    field_simp
  let T := euclideanMatrixOperator (hermitianOfCoordinates z).val
  have hTest : ‖⟪av,T av⟫_ℂ‖ ≤ B := hNorm v hv.le
  have hOriginal : ‖⟪u,T u⟫_ℂ‖ ≤ q^2*B := by
    simp only [hAv,map_smul,inner_smul_left,inner_smul_right,norm_mul,starRingEnd_apply,norm_star,
      Complex.norm_real,Real.norm_of_nonneg hqpos.le]
    rw [← mul_assoc,← pow_two]
    exact mul_le_mul_of_nonneg_left hTest (sq_nonneg _)
  have hReal : -(q^2*B) ≤ (⟪u,T u⟫_ℂ).re :=
    (neg_le_neg ((Complex.abs_re_le_norm _).trans hOriginal)).trans (neg_abs_le _)
  have hSmall := mul_lt_mul_of_pos_left hB (sq_pos_of_pos hqpos)
  have hNoise := mul_le_mul_of_nonneg_left hReal (Real.sqrt_nonneg τ)
  rw [hEig,eigenvalue_eq_real_inner]
  change -η < (⟪u,euclideanMatrixOperator A.val u⟫_ℂ).re
  rw [inner_shifted_hermitian]
  change -η < (∑ i, x i*‖u i‖^2)+Real.sqrt τ*(⟪u,T u⟫_ℂ).re
  nlinarith only [hq2,hSmall,hNoise]

end
end AggarwalHuang
