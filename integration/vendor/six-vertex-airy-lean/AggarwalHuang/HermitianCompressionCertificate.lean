import AggarwalHuang.HermitianRayleighNet

/-!
# Rayleigh certificates from a three-dimensional compression
-/

namespace AggarwalHuang

open Matrix SixVertexJams.Dyson
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-- The spectral expansion of the real Rayleigh form in an eigenbasis. -/
theorem hermitianRayleighValue_eq_weighted_eigenvalues {n : ℕ}
    (A : HermitianMatrix (Fin n)) (v : EuclideanSpace ℂ (Fin n)) :
    hermitianRayleighValue A v =
      ∑ i, ‖A.property.eigenvectorBasis.repr v i‖ ^ 2 * A.property.eigenvalues i := by
  classical
  let B := A.property.eigenvectorBasis
  let D := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val
  let w := B.repr v
  have hD (i : Fin n) : D (B i) = (A.property.eigenvalues i : ℂ) • B i := by
    apply WithLp.ofLp_injective 2
    simp only [D, ofLp_toEuclideanCLM]
    exact A.property.mulVec_eigenvectorBasis i
  have hDv : D v = ∑ i, (w i * (A.property.eigenvalues i : ℂ)) • B i := by
    rw [← B.sum_repr v] at ⊢
    simp only [map_sum, map_smul, hD, smul_smul]
    rfl
  rw [hermitianRayleighValue_eq_inner]
  change (⟪v, D v⟫_ℂ).re = ∑ i, ‖w i‖ ^ 2 * A.property.eigenvalues i
  rw [hDv, ← (B.sum_repr v), ← show B.repr v = w from rfl]
  rw [B.orthonormal.inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Any unit-vector Rayleigh value is bounded above by some eigenvalue. -/
theorem exists_eigenvalue_ge_hermitianRayleighValue {n : ℕ}
    (A : HermitianMatrix (Fin n)) {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ i : Fin n, hermitianRayleighValue A v ≤ A.property.eigenvalues i := by
  classical
  let w := A.property.eigenvectorBasis.repr v
  have hsum : ∑ i, ‖w i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, hv, one_pow]
  have hN : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ A.property.eigenvalues hN
  refine ⟨i, ?_⟩
  rw [hermitianRayleighValue_eq_weighted_eigenvalues]
  change ∑ j, ‖w j‖ ^ 2 * A.property.eigenvalues j ≤ A.property.eigenvalues i
  calc
    _ ≤ ∑ j, ‖w j‖ ^ 2 * A.property.eigenvalues i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The real matrix coefficient of a Hermitian operator between two vectors. -/
def hermitianCompressionEntry {n : ℕ} (A : HermitianMatrix (Fin n))
    (u v : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val v⟫_ℂ).re

theorem hermitianCompressionEntry_symm {n : ℕ} (A : HermitianMatrix (Fin n))
    (u v : EuclideanSpace ℂ (Fin n)) :
    hermitianCompressionEntry A u v = hermitianCompressionEntry A v u := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val
  have hT : A.val.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr A.property
  change (⟪u, T v⟫_ℂ).re = (⟪v, T u⟫_ℂ).re
  have h := hT u v
  change ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ at h
  have hc : conj ⟪v, T u⟫_ℂ = ⟪T u, v⟫_ℂ := inner_conj_symm (T u) v
  calc
    _ = (⟪T u, v⟫_ℂ).re := (congrArg Complex.re h).symm
    _ = (conj ⟪v, T u⟫_ℂ).re := (congrArg Complex.re hc).symm
    _ = _ := Complex.conj_re _

/-- A three-dimensional tridiagonal compression with diagonal bounded below by
`d` and its two adjacent off-diagonal coefficients bounded below by `e`
certifies an eigenvalue at least `d + √2 * e`. -/
theorem exists_eigenvalue_ge_of_tridiagonal_compression {n : ℕ}
    (A : HermitianMatrix (Fin n)) (u : Fin 3 → EuclideanSpace ℂ (Fin n))
    (hu : Orthonormal ℂ u) {d e : ℝ}
    (hdiag : ∀ i, d ≤ hermitianCompressionEntry A (u i) (u i))
    (h01 : e ≤ hermitianCompressionEntry A (u 0) (u 1))
    (h12 : e ≤ hermitianCompressionEntry A (u 1) (u 2))
    (h02 : hermitianCompressionEntry A (u 0) (u 2) = 0) :
    ∃ i : Fin n, d + Real.sqrt 2 * e ≤ A.property.eigenvalues i := by
  classical
  let a : Fin 3 → ℝ := ![1/2, (Real.sqrt 2)⁻¹, 1/2]
  let B i j := hermitianCompressionEntry A (u i) (u j)
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val
  let v : EuclideanSpace ℂ (Fin n) := ∑ i, ((a i : ℝ) : ℂ) • u i
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs' : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, hsq, one_div]
  have ha (i : Fin 3) : 0 ≤ a i := by fin_cases i <;> simp [a, hs.le]
  have hva : ‖v‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (⟪∑ i, ((a i : ℝ) : ℂ) • u i, ∑ i, ((a i : ℝ) : ℂ) • u i⟫_ℂ).re = _
    rw [hu.inner_sum, Complex.re_sum]
    simp only [Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Complex.ofReal_re,
      Fin.sum_univ_three]
    change (1 / 2 : ℝ) ^ 2 + (Real.sqrt 2)⁻¹ ^ 2 + (1 / 2 : ℝ) ^ 2 = 1
    rw [hs']
    norm_num
  have hv : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v]
  have hV : hermitianRayleighValue A v = ∑ i, ∑ j, a i * a j * B i j := by
    rw [hermitianRayleighValue_eq_inner]
    change (⟪v, T v⟫_ℂ).re = _
    simp only [v, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    change ((a i : ℂ) * ((a j : ℂ) * ⟪u j, T (u i)⟫_ℂ)).re = _
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.ofReal_re]
    change a i * a j * hermitianCompressionEntry A (u j) (u i) =
      a i * a j * hermitianCompressionEntry A (u i) (u j)
    rw [hermitianCompressionEntry_symm A (u j) (u i)]
  let L : Fin 3 → Fin 3 → ℝ := ![![d, e, 0], ![e, d, e], ![0, e, d]]
  have hentry (i j : Fin 3) : L i j ≤ B i j := by
    have h10 : e ≤ B 1 0 := (h01.trans_eq (hermitianCompressionEntry_symm A (u 0) (u 1)))
    have h21 : e ≤ B 2 1 := (h12.trans_eq (hermitianCompressionEntry_symm A (u 1) (u 2)))
    have h20 : B 2 0 = 0 := (hermitianCompressionEntry_symm A (u 2) (u 0)).trans h02
    fin_cases i <;> fin_cases j <;> simp [L]
    · exact hdiag 0
    · exact h01
    · exact h02.symm ▸ le_rfl
    · exact h10
    · exact hdiag 1
    · exact h12
    · exact h20.symm ▸ le_rfl
    · exact h21
    · exact hdiag 2
  have hL : ∑ i, ∑ j, a i * a j * L i j = d + Real.sqrt 2 * e := by
    have hInv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      apply (inv_eq_one_div (Real.sqrt 2)).trans
      exact (div_eq_div_iff (ne_of_gt hs) (by norm_num)).2 (by nlinarith)
    simp only [Fin.sum_univ_three]
    simp [a, L, hInv]
    ring_nf
    rw [hsq]
    ring
  obtain ⟨i, hi⟩ := exists_eigenvalue_ge_hermitianRayleighValue A hv
  refine ⟨i, le_trans ?_ hi⟩
  rw [hV, ← hL]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hentry i j) (mul_nonneg (ha i) (ha j))

end
end AggarwalHuang
