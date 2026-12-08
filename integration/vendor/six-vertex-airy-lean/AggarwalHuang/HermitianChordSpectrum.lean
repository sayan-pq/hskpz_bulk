import AggarwalHuang.HermitianDysonJoint
import AggarwalHuang.HermitianRayleighNet
import SixVertexJams.HermitianSpectralBridgeTransition

/-!
# Spectral bounds on the matrix chord
-/

namespace AggarwalHuang

open Matrix Set SixVertexJams.Dyson
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

private def increasingEigenvalueIndex (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))

private theorem finiteIncreasingEigenvalues_eq_index {n : ℕ} (A : HermitianMatrix (Fin n))
    (i : Fin n) : finiteIncreasingEigenvalues A i = A.property.eigenvalues (increasingEigenvalueIndex n i) := by
  simp only [finiteIncreasingEigenvalues,increasingEigenvalues,sortedEigenvalues,
    increasingEigenvalueIndex,Matrix.IsHermitian.eigenvalues,Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

theorem finiteIncreasingEigenvalues_abs_le_opNorm {n : ℕ} (A : HermitianMatrix (Fin n)) (i : Fin n) :
    |finiteIncreasingEigenvalues A i| ≤ ‖A.val‖ := by
  let j := increasingEigenvalueIndex n i
  let v := A.property.eigenvectorBasis j
  let D := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val
  have hv : ‖v‖ = 1 := A.property.eigenvectorBasis.orthonormal.norm_eq_one j
  rw [finiteIncreasingEigenvalues_eq_index,← hermitianRayleighValue_eigenvector A j,
    hermitianRayleighValue_eq_inner]
  change |(⟪v,D v⟫_ℂ).re| ≤ ‖D‖
  calc
    _ ≤ ‖⟪v,D v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖*‖D v‖ := norm_inner_le_norm _ _
    _ ≤ ‖D‖ := by
      simpa only [hv,one_mul,mul_one] using D.le_opNorm v

theorem hermitian_opNorm_le_of_increasingEigenvalues {n : ℕ} (A : HermitianMatrix (Fin n))
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, |finiteIncreasingEigenvalues A i| ≤ R) :
    ‖A.val‖ ≤ R := by
  apply hermitian_opNorm_le_of_eigenvalues A hR
  intro i
  simpa only [finiteIncreasingEigenvalues_eq_index,Equiv.apply_symm_apply] using
    h ((increasingEigenvalueIndex n).symm i)

theorem hermitianChordSpectrum_abs_le {n : ℕ} {s t R : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hR : 0 ≤ R) (X z : HermitianCoordinates n)
    (hX : ∀ i, |hermitianCoordinateSpectrum X i| ≤ R)
    (hZ : ∀ i, |hermitianCoordinateSpectrum (X+z) i| ≤ R) (i : Fin n) :
    |(hermitianChordSpectrum s t X z).val i| ≤ R := by
  let a := s/(s+t)
  have ha : 0 ≤ a := div_nonneg hs.le (add_pos hs ht).le
  have ha₁ : a ≤ 1 := (div_le_one (add_pos hs ht)).mpr (le_add_of_nonneg_right ht.le)
  have hA := hermitian_opNorm_le_of_increasingEigenvalues (hermitianOfCoordinates X) hR hX
  have hB := hermitian_opNorm_le_of_increasingEigenvalues (hermitianOfCoordinates (X+z)) hR hZ
  have he : X+a • z = (1-a) • X+a • (X+z) := by
    rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul]
  change |finiteIncreasingEigenvalues (hermitianOfCoordinates (X+a • z)) i| ≤ R
  apply (finiteIncreasingEigenvalues_abs_le_opNorm _ i).trans
  rw [he,hermitianOfCoordinates_add,hermitianOfCoordinates_smul,hermitianOfCoordinates_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha₁),Real.norm_of_nonneg ha]
  calc
    _ ≤ (1-a)*R+a*R := add_le_add
      (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ha₁)) (mul_le_mul_of_nonneg_left hB ha)
    _ = R := by ring

end

end AggarwalHuang
