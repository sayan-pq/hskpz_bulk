import AggarwalHuang.HermitianRayleighNet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ordered eigenvalues and operator-norm perturbations
-/

namespace AggarwalHuang

open Matrix Set SixVertexJams.Dyson
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

noncomputable section

private def rankedEigenvalues {n : ℕ} (A : HermitianMatrix (Fin n)) (i : Fin n) : ℝ :=
  sortedEigenvalues A (i.cast (Fintype.card_fin n).symm)

private theorem rankedEigenvalues_antitone {n : ℕ} (A : HermitianMatrix (Fin n)) :
    Antitone (rankedEigenvalues A) :=
  fun _ _ h => sortedEigenvalues_antitone A (Fin.le_def.mpr (Fin.le_def.mp h))

private def rankedEigenvectors {n : ℕ} (A : HermitianMatrix (Fin n)) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  A.property.eigenvectorBasis.reindex e.symm

private theorem rankedEigenvectors_eigenvalue {n : ℕ} (A : HermitianMatrix (Fin n)) (i : Fin n) :
    Matrix.toEuclideanLin A.val (rankedEigenvectors A i) =
      (rankedEigenvalues A i : ℂ) • rankedEigenvectors A i := by
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  have h := A.property.mulVec_eigenvectorBasis (e i)
  have hVal : A.property.eigenvalues (e i) = rankedEigenvalues A i := by
    simp only [Matrix.IsHermitian.eigenvalues,e,Equiv.trans_apply,Equiv.symm_apply_apply,
      rankedEigenvalues,sortedEigenvalues]
    rfl
  rw [hVal] at h
  apply WithLp.ofLp_injective 2
  simpa only [rankedEigenvectors, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
    Matrix.toEuclideanLin, LinearEquiv.trans_apply] using! h

private theorem hermitianRayleighValue_sum_ranked {n : ℕ} (A : HermitianMatrix (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) :
    hermitianRayleighValue A v =
      ∑ i, rankedEigenvalues A i * ‖⟪rankedEigenvectors A i,v⟫_ℂ‖^2 := by
  let b := rankedEigenvectors A
  let T := Matrix.toEuclideanLin A.val
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr A.property
  rw [hermitianRayleighValue_eq_inner]
  change (⟪v,T v⟫_ℂ).re = _
  rw [← b.sum_inner_mul_inner, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hEigen : T (b i) = (rankedEigenvalues A i : ℂ) • b i :=
    rankedEigenvectors_eigenvalue A i
  rw [← hT (b i) v,hEigen,inner_smul_left,Complex.conj_ofReal]
  rw [show ⟪v,b i⟫_ℂ * ((rankedEigenvalues A i : ℂ)*⟪b i,v⟫_ℂ) =
    (rankedEigenvalues A i : ℂ)*(⟪v,b i⟫_ℂ*⟪b i,v⟫_ℂ) by ring,
    Complex.re_ofReal_mul]
  congr 1
  change RCLike.re (⟪v,b i⟫_ℂ*⟪b i,v⟫_ℂ) = ‖⟪b i,v⟫_ℂ‖^2
  rw [inner_mul_symm_re_eq_norm,norm_mul,← inner_conj_symm v (b i),
    starRingEnd_apply,norm_star,pow_two]

private theorem exists_unitVector_for_rankedRayleighPair {n : ℕ}
    (A B : HermitianMatrix (Fin (n+1))) (i : Fin (n+1)) :
    ∃ v : EuclideanSpace ℂ (Fin (n+1)), ‖v‖ = 1 ∧
      (∀ j, i < j → ⟪rankedEigenvectors A j,v⟫_ℂ = 0) ∧
      ∀ j, j < i → ⟪rankedEigenvectors B j,v⟫_ℂ = 0 := by
  let F : EuclideanSpace ℂ (Fin (n+1)) →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi fun j => if i.succAbove j < i then (innerSL ℂ (rankedEigenvectors B (i.succAbove j))).toLinearMap
      else (innerSL ℂ (rankedEigenvectors A (i.succAbove j))).toLinearMap
  have hDim : Module.finrank ℂ (Fin n → ℂ) < Module.finrank ℂ (EuclideanSpace ℂ (Fin (n+1))) := by
    rw [finrank_euclideanSpace_fin,Module.finrank_pi_fintype]
    simp
  obtain ⟨w,hw,hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hDim)
  let v := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hv : ‖v‖ = 1 := by
    rw [show v = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  have hF : F w = 0 := LinearMap.mem_ker.mp hw
  have hNull (j : Fin n) : (if i.succAbove j < i then
      ⟪rankedEigenvectors B (i.succAbove j),w⟫_ℂ else ⟪rankedEigenvectors A (i.succAbove j),w⟫_ℂ) = 0 := by
    have hh := congrFun hF j
    change ((if i.succAbove j < i then _ else _) : EuclideanSpace ℂ (Fin (n+1)) →ₗ[ℂ] ℂ) w = 0 at hh
    split_ifs at hh ⊢ <;> exact hh
  have hIndex (j : Fin (n+1)) (hj : j ≠ i) : ∃ k, i.succAbove k = j := by
    change j ∈ range i.succAbove
    rw [Fin.range_succAbove, mem_compl_iff,mem_singleton_iff]
    exact hj
  refine ⟨v,hv,?_,?_⟩
  · intro j hj
    obtain ⟨k,rfl⟩ := hIndex j (ne_of_gt hj)
    have h := hNull k
    rw [if_neg (not_lt_of_ge hj.le)] at h
    simp only [v,inner_smul_right,h,mul_zero]
  · intro j hj
    obtain ⟨k,rfl⟩ := hIndex j (ne_of_lt hj)
    have h := hNull k
    rw [if_pos hj] at h
    simp only [v,inner_smul_right,h,mul_zero]

private theorem rankedEigenvalues_sub_le_opNorm {n : ℕ}
    (A B : HermitianMatrix (Fin (n+1))) (i : Fin (n+1)) :
    rankedEigenvalues A i-rankedEigenvalues B i ≤ ‖A.val-B.val‖ := by
  obtain ⟨v,hV,hA,hB⟩ := exists_unitVector_for_rankedRayleighPair A B i
  have hLow : rankedEigenvalues A i ≤ hermitianRayleighValue A v := by
    have hSum := (rankedEigenvectors A).sum_sq_norm_inner_right v
    rw [hV,one_pow] at hSum
    rw [hermitianRayleighValue_sum_ranked,← mul_one (rankedEigenvalues A i),← hSum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rcases le_or_gt j i with hj | hj
    · exact mul_le_mul_of_nonneg_right (rankedEigenvalues_antitone A hj) (sq_nonneg _)
    · rw [hA j hj,norm_zero,zero_pow (by decide),mul_zero,mul_zero]
  have hHigh : hermitianRayleighValue B v ≤ rankedEigenvalues B i := by
    have hSum := (rankedEigenvectors B).sum_sq_norm_inner_right v
    rw [hV,one_pow] at hSum
    rw [hermitianRayleighValue_sum_ranked,← mul_one (rankedEigenvalues B i),← hSum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rcases le_or_gt i j with hj | hj
    · exact mul_le_mul_of_nonneg_right (rankedEigenvalues_antitone B hj) (sq_nonneg _)
    · rw [hB j hj,norm_zero,zero_pow (by decide),mul_zero,mul_zero]
  have hDiff : hermitianRayleighValue A v-hermitianRayleighValue B v ≤ ‖A.val-B.val‖ := by
    rw [hermitianRayleighValue_eq_inner,hermitianRayleighValue_eq_inner,← Complex.sub_re,← inner_sub_right,
      ← ContinuousLinearMap.sub_apply,← map_sub]
    let D := Matrix.toEuclideanCLM (n := Fin (n+1)) (𝕜 := ℂ) (A.val-B.val)
    have hN : ‖D v‖ ≤ ‖A.val-B.val‖ := by
      simpa only [hV, mul_one, D, ← Matrix.cstar_norm_def] using! D.le_opNorm v
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (by simpa only [hV,one_mul] using hN))
  linarith

/-- The ordered eigenvalues of Hermitian matrices are 1-Lipschitz in operator norm. -/
theorem sortedEigenvalues_abs_sub_le_opNorm {n : ℕ} (A B : HermitianMatrix (Fin n))
    (i : Fin (Fintype.card (Fin n))) :
    |sortedEigenvalues A i-sortedEigenvalues B i| ≤ ‖A.val-B.val‖ := by
  cases n with
  | zero => exact Fin.elim0 (i.cast (Fintype.card_fin 0))
  | succ n =>
    let j := i.cast (Fintype.card_fin (n+1))
    have hA : rankedEigenvalues A j = sortedEigenvalues A i := by simp [rankedEigenvalues,j]
    have hB : rankedEigenvalues B j = sortedEigenvalues B i := by simp [rankedEigenvalues,j]
    rw [← hA,← hB]
    apply abs_le.mpr
    refine ⟨?_,rankedEigenvalues_sub_le_opNorm A B j⟩
    have h := rankedEigenvalues_sub_le_opNorm B A j
    rw [norm_sub_rev] at h
    linarith

end
end AggarwalHuang
