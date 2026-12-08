import Mathlib.LinearAlgebra.UnitaryGroup
import AggarwalHuang.HermitianCompressionCertificate
import AggarwalHuang.HermitianGaussianRow

/-!
# Two steps of the Lanczos compression for a Hermitian matrix
-/

namespace AggarwalHuang

open Matrix SixVertexJams.Dyson
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-- The first standard unit vector. -/
def hermitianHead (n : ℕ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  EuclideanSpace.single 0 1

/-- Embed a vector in the consecutive coordinates after the first coordinate. -/
def hermitianTail {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp v))

@[simp] theorem hermitianTail_zero {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    hermitianTail v 0 = 0 := rfl

@[simp] theorem hermitianTail_succ {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    hermitianTail v i.succ = v i := rfl

@[simp] theorem hermitianHead_norm (n : ℕ) : ‖hermitianHead n‖ = 1 := by
  simp [hermitianHead]

@[simp] theorem hermitianHead_inner_tail {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ⟪hermitianHead n, hermitianTail v⟫_ℂ = 0 := by
  simp [hermitianHead, EuclideanSpace.inner_single_left]

@[simp] theorem hermitianTail_inner_head {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ⟪hermitianTail v, hermitianHead n⟫_ℂ = 0 := by
  simp [hermitianHead, EuclideanSpace.inner_single_right]

@[simp] theorem hermitianTail_inner_tail {n : ℕ} (v w : EuclideanSpace ℂ (Fin n)) :
    ⟪hermitianTail v, hermitianTail w⟫_ℂ = ⟪v, w⟫_ℂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]

@[simp] theorem hermitianTail_norm {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ‖hermitianTail v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hermitianTail_inner_tail]

/-- The unit vector pointing in the direction of a nonzero vector. -/
def hermitianUnitDirection {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  ((‖v‖⁻¹ : ℝ) : ℂ) • v

theorem hermitianUnitDirection_norm {n : ℕ} {v : EuclideanSpace ℂ (Fin n)}
    (hv : 0 < ‖v‖) : ‖hermitianUnitDirection v‖ = 1 := by
  simp [hermitianUnitDirection, norm_smul, Complex.norm_real, inv_mul_cancel₀ hv.ne']

theorem norm_smul_hermitianUnitDirection {n : ℕ} {v : EuclideanSpace ℂ (Fin n)}
    (hv : 0 < ‖v‖) : (‖v‖ : ℂ) • hermitianUnitDirection v = v := by
  rw [hermitianUnitDirection, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hv.ne',
    Complex.ofReal_one, one_smul]

theorem inner_hermitianUnitDirection_self {n : ℕ} {v : EuclideanSpace ℂ (Fin n)}
    (hv : 0 < ‖v‖) : ⟪hermitianUnitDirection v, v⟫_ℂ = (‖v‖ : ℂ) := by
  calc
    _ = ⟪hermitianUnitDirection v, (‖v‖ : ℂ) • hermitianUnitDirection v⟫_ℂ :=
      congrArg (fun w => ⟪hermitianUnitDirection v, w⟫_ℂ)
        (norm_smul_hermitianUnitDirection hv).symm
    _ = _ := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hermitianUnitDirection_norm hv]
      simp

/-- Pick an orthonormal basis with specified first vector. -/
theorem exists_orthonormalBasis_head {n : ℕ} {v : EuclideanSpace ℂ (Fin (n + 1))}
    (hv : ‖v‖ = 1) :
    ∃ B : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ (Fin (n + 1))), B 0 = v := by
  let f : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) := fun _ => v
  have h : Orthonormal ℂ (({0} : Set (Fin (n + 1))).restrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    rw [hij, if_pos rfl]
    change ⟪v,v⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hv]
    norm_num
  obtain ⟨B, hB⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨B, hB 0 rfl⟩

private def hermitianMatrixOperatorEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃⋆*
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toEquiv := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toEquiv
  map_mul' := map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
  map_star' := map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))

/-- Regard a matrix unitary as the isometric operator it defines in Euclidean coordinates. -/
def hermitianUnitaryOperator {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  Unitary.linearIsometryEquiv
    (Unitary.mapEquiv (hermitianMatrixOperatorEquiv n) U)

theorem hermitianUnitaryOperator_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    hermitianUnitaryOperator U v = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U.val v := rfl

theorem exists_hermitianUnitaryOperator_head {n : ℕ} {v : EuclideanSpace ℂ (Fin (n + 1))}
    (hv : ‖v‖ = 1) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      hermitianUnitaryOperator U (hermitianHead n) = v := by
  obtain ⟨B, hB⟩ := exists_orthonormalBasis_head hv
  let E := B.repr.symm
  let F := Unitary.mapEquiv (hermitianMatrixOperatorEquiv (n+1))
  let U := F.symm (Unitary.linearIsometryEquiv.symm E)
  refine ⟨U, ?_⟩
  change Unitary.linearIsometryEquiv (F (F.symm (Unitary.linearIsometryEquiv.symm E))) (hermitianHead n) = v
  rw [F.apply_symm_apply, Unitary.linearIsometryEquiv.apply_symm_apply]
  change B.repr.symm (EuclideanSpace.single 0 1) = v
  rw [← B.repr_self, B.repr.symm_apply_apply, hB]

/-- Conjugating the minor changes its compression by rotating the test vectors. -/
theorem hermitianCompressionEntry_unitaryCoordinates {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (z : HermitianCoordinate n → ℝ)
    (v w : EuclideanSpace ℂ (Fin n)) :
    hermitianCompressionEntry (hermitianOfCoordinates (unitaryHermitianCoordinates (star U) z)) v w =
      hermitianCompressionEntry (hermitianOfCoordinates z)
        (hermitianUnitaryOperator U v) (hermitianUnitaryOperator U w) := by
  let L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hA : hermitianOfCoordinates (unitaryHermitianCoordinates (star U) z) =
      unitaryConjugateHermitian (star U) (hermitianOfCoordinates z) :=
    hermitianOfCoordinates_coordinatesOfHermitian _
  rw [hA, hermitianCompressionEntry, hermitianCompressionEntry,
    hermitianUnitaryOperator_apply, hermitianUnitaryOperator_apply]
  change (⟪v, L (star U.val * (hermitianOfCoordinates z).val * star (star U.val)) w⟫_ℂ).re =
    (⟪L U.val v, L (hermitianOfCoordinates z).val (L U.val w)⟫_ℂ).re
  rw [star_star, map_mul, map_mul, map_star]
  change (⟪v, star (L U.val) (L (hermitianOfCoordinates z).val (L U.val w))⟫_ℂ).re = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem hermitianCLM_apply {n : ℕ} (A : HermitianMatrix (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val v i = ∑ j, A.val i j * v j := by
  change (WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val v)) i = _
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

theorem hermitianCompressionEntry_head_head {n : ℕ}
    (r : HermitianFirstRowCoordinate n → ℝ) (z : HermitianCoordinate n → ℝ) :
    hermitianCompressionEntry (hermitianOfCoordinates (joinHermitianCoordinates (r,z)))
      (hermitianHead n) (hermitianHead n) = r (.inl ()) := by
  unfold hermitianCompressionEntry hermitianHead
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, hermitianCLM_apply, Fin.sum_univ_succ]
  simp [PiLp.single_apply, Fin.succ_ne_zero, joinHermitianCoordinates_first_diagonal]

theorem hermitianCompressionEntry_tail_head {n : ℕ}
    (r : HermitianFirstRowCoordinate n → ℝ) (z : HermitianCoordinate n → ℝ)
    (v : EuclideanSpace ℂ (Fin n)) :
    hermitianCompressionEntry (hermitianOfCoordinates (joinHermitianCoordinates (r,z)))
      (hermitianTail v) (hermitianHead n) = (⟪v, lowerFirstHermitianColumn r⟫_ℂ).re := by
  unfold hermitianCompressionEntry
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, hermitianTail_zero, inner_zero_left,
    zero_add, hermitianTail_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hermitianCLM_apply, Fin.sum_univ_succ]
  simp [hermitianHead, PiLp.single_apply, Fin.succ_ne_zero, joinHermitianCoordinates_first_column]

theorem hermitianCompressionEntry_tail_tail {n : ℕ}
    (r : HermitianFirstRowCoordinate n → ℝ) (z : HermitianCoordinate n → ℝ)
    (v w : EuclideanSpace ℂ (Fin n)) :
    hermitianCompressionEntry (hermitianOfCoordinates (joinHermitianCoordinates (r,z)))
      (hermitianTail v) (hermitianTail w) =
      hermitianCompressionEntry (hermitianOfCoordinates z) v w := by
  unfold hermitianCompressionEntry
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, hermitianTail_zero, inner_zero_left,
    zero_add, hermitianTail_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hermitianCLM_apply, hermitianCLM_apply, Fin.sum_univ_succ]
  simp [joinHermitianCoordinates_minor]

/-- Two rows of the Lanczos compression and the last diagonal suffice to
produce an eigenvalue above the specified threshold. -/
theorem exists_eigenvalue_ge_of_lanczos_rows {n : ℕ}
    (r : HermitianFirstRowCoordinate (n + 1) → ℝ) (z : HermitianCoordinate (n + 1) → ℝ)
    (s : HermitianFirstRowCoordinate n → ℝ) (w : HermitianCoordinate n → ℝ)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hU : hermitianUnitaryOperator U (hermitianHead n) =
      hermitianUnitDirection (lowerFirstHermitianColumn r))
    (hW : unitaryHermitianCoordinates (star U) z = joinHermitianCoordinates (s,w))
    {d e : ℝ} (he : 0 < e)
    (hrd : d ≤ r (.inl ())) (hsd : d ≤ s (.inl ()))
    (hre : e ≤ ‖lowerFirstHermitianColumn r‖) (hse : e ≤ ‖lowerFirstHermitianColumn s‖)
    (hwd : d ≤ hermitianCompressionEntry (hermitianOfCoordinates w)
      (hermitianUnitDirection (lowerFirstHermitianColumn s))
      (hermitianUnitDirection (lowerFirstHermitianColumn s))) :
    ∃ i, d + Real.sqrt 2 * e ≤
      (hermitianOfCoordinates (joinHermitianCoordinates (r,z))).property.eigenvalues i := by
  let A := hermitianOfCoordinates (joinHermitianCoordinates (r,z))
  let E := hermitianUnitaryOperator U
  let a := hermitianHead n
  let b := hermitianUnitDirection (lowerFirstHermitianColumn s)
  let x := hermitianHead (n+1)
  let y := hermitianTail (E a)
  let v := hermitianTail (E (hermitianTail b))
  let u : Fin 3 → EuclideanSpace ℂ (Fin (n + 2)) := ![x, y, v]
  have hr : 0 < ‖lowerFirstHermitianColumn r‖ := he.trans_le hre
  have hs : 0 < ‖lowerFirstHermitianColumn s‖ := he.trans_le hse
  have hb : ‖b‖ = 1 := hermitianUnitDirection_norm hs
  have hu0 : u 0 = x := rfl
  have hu1 : u 1 = y := rfl
  have hu2 : u 2 = v := rfl
  have hxy : ⟪x, y⟫_ℂ = 0 := hermitianHead_inner_tail _
  have hxv : ⟪x, v⟫_ℂ = 0 := hermitianHead_inner_tail _
  have hyv : ⟪y, v⟫_ℂ = 0 := by
    change ⟪hermitianTail (E a), hermitianTail (E (hermitianTail b))⟫_ℂ = _
    rw [hermitianTail_inner_tail, E.inner_map_map, hermitianHead_inner_tail]
  have hn (i : Fin 3) : ‖u i‖ = 1 := by
    fin_cases i
    · exact hermitianHead_norm _
    · exact (hermitianTail_norm _).trans ((E.norm_map _).trans (hermitianHead_norm _))
    · exact (hermitianTail_norm _).trans ((E.norm_map _).trans ((hermitianTail_norm _).trans hb))
  have hOrth : Orthonormal ℂ u := by
    refine ⟨hn, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hxy
    · exact hxv
    · exact ((inner_conj_symm (𝕜 := ℂ) y x).symm.trans (by rw [hxy, map_zero]))
    · exact (hij rfl).elim
    · exact hyv
    · exact ((inner_conj_symm (𝕜 := ℂ) v x).symm.trans (by rw [hxv, map_zero]))
    · exact ((inner_conj_symm (𝕜 := ℂ) v y).symm.trans (by rw [hyv, map_zero]))
    · exact (hij rfl).elim
  have hcomp (p q : EuclideanSpace ℂ (Fin (n+1))) :
      hermitianCompressionEntry A (hermitianTail (E p)) (hermitianTail (E q)) =
      hermitianCompressionEntry (hermitianOfCoordinates (joinHermitianCoordinates (s,w))) p q := by
    rw [hermitianCompressionEntry_tail_tail, ← hermitianCompressionEntry_unitaryCoordinates, hW]
  apply exists_eigenvalue_ge_of_tridiagonal_compression A u hOrth
  · intro i
    fin_cases i
    · change d ≤ hermitianCompressionEntry A (hermitianHead (n+1)) (hermitianHead (n+1))
      rw [hermitianCompressionEntry_head_head]
      exact hrd
    · change d ≤ hermitianCompressionEntry A (hermitianTail (E a)) (hermitianTail (E a))
      rw [hcomp, hermitianCompressionEntry_head_head]
      exact hsd
    · change d ≤ hermitianCompressionEntry A (hermitianTail (E (hermitianTail b)))
        (hermitianTail (E (hermitianTail b)))
      rw [hcomp, hermitianCompressionEntry_tail_tail]
      exact hwd
  · rw [hu0, hu1, hermitianCompressionEntry_symm, hermitianCompressionEntry_tail_head]
    change E a = hermitianUnitDirection (lowerFirstHermitianColumn r) at hU
    rw [hU, inner_hermitianUnitDirection_self hr, Complex.ofReal_re]
    exact hre
  · rw [hu1, hu2, hcomp, hermitianCompressionEntry_symm, hermitianCompressionEntry_tail_head]
    rw [inner_hermitianUnitDirection_self hs, Complex.ofReal_re]
    exact hse
  · rw [hu0, hu2, hermitianCompressionEntry_symm, hermitianCompressionEntry_tail_head]
    change E a = hermitianUnitDirection (lowerFirstHermitianColumn r) at hU
    have hh : lowerFirstHermitianColumn r = (‖lowerFirstHermitianColumn r‖ : ℂ) • E a := by
      rw [hU, norm_smul_hermitianUnitDirection hr]
    conv_lhs => rw [hh, inner_smul_right, E.inner_map_map, hermitianTail_inner_head, mul_zero, Complex.zero_re]

end
end AggarwalHuang
