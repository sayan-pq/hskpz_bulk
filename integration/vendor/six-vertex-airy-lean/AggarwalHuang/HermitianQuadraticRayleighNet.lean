import AggarwalHuang.HermitianCompressionCertificate

/-!
# Quadratic error of the Rayleigh quotient near a unit eigenvector
-/

namespace AggarwalHuang

open Matrix Metric SixVertexJams.Dyson
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

noncomputable section

/-- The linear variation at a unit eigenvector vanishes along the unit sphere. -/
theorem hermitianRayleighValue_sub_eigenvector {n : ℕ} (A : HermitianMatrix (Fin n))
    (i : Fin n) {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1) :
    let u := A.property.eigenvectorBasis i
    hermitianRayleighValue A u - hermitianRayleighValue A v =
      A.property.eigenvalues i * ‖u-v‖^2 - hermitianRayleighValue A (u-v) := by
  let u := A.property.eigenvectorBasis i
  let w := u-v
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val
  let l := A.property.eigenvalues i
  change hermitianRayleighValue A u - hermitianRayleighValue A v =
    l * ‖w‖^2 - hermitianRayleighValue A w
  have hu : ‖u‖ = 1 := A.property.eigenvectorBasis.orthonormal.1 i
  have hTu : T u = (l : ℂ) • u := by
    apply WithLp.ofLp_injective 2
    rw [show WithLp.ofLp (T u) = A.val *ᵥ ⇑u from ofLp_toEuclideanCLM _ _]
    exact A.property.mulVec_eigenvectorBasis i
  have hre (a b : EuclideanSpace ℂ (Fin n)) : (⟪a,b⟫_ℂ).re = (⟪b,a⟫_ℂ).re := by
    have h : conj ⟪b,a⟫_ℂ = ⟪a,b⟫_ℂ := inner_conj_symm a b
    calc
      _ = (conj ⟪b,a⟫_ℂ).re := (congrArg Complex.re h).symm
      _ = _ := Complex.conj_re _
  have hcross₁ : (⟪w, T u⟫_ℂ).re = l * (⟪u,w⟫_ℂ).re := by
    rw [hTu, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hre w u]
  have hcross₂ : (⟪u, T w⟫_ℂ).re = l * (⟪u,w⟫_ℂ).re :=
    (hermitianCompressionEntry_symm A u w).trans hcross₁
  have hnorm : 2*(⟪u,w⟫_ℂ).re = ‖w‖^2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    change 2*(⟪u,w⟫_ℂ).re = (⟪w,w⟫_ℂ).re
    have huu : (⟪u,u⟫_ℂ).re = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu]
      simp
    have hvv : (⟪v,v⟫_ℂ).re = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv]
      simp
    simp only [w, inner_sub_left, inner_sub_right, Complex.sub_re]
    rw [huu, hvv, hre v u]
    ring
  have hvv : (⟪v,T v⟫_ℂ).re =
      (⟪u,T u⟫_ℂ).re - (⟪u,T w⟫_ℂ).re - (⟪w,T u⟫_ℂ).re + (⟪w,T w⟫_ℂ).re := by
    conv_lhs => rw [show v = u-w by simp [w], map_sub, inner_sub_left, inner_sub_right,
      inner_sub_right, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    ring
  simp only [hermitianRayleighValue_eq_inner]
  change (⟪u,T u⟫_ℂ).re - (⟪v,T v⟫_ℂ).re = l * ‖w‖^2 - (⟪w,T w⟫_ℂ).re
  rw [hvv, hcross₁, hcross₂, ← hnorm]
  ring

private theorem abs_hermitianRayleighValue_le_sq_norm {n : ℕ}
    (A : HermitianMatrix (Fin n)) (v : EuclideanSpace ℂ (Fin n)) :
    |hermitianRayleighValue A v| ≤ ‖A.val‖ * ‖v‖^2 := by
  rw [hermitianRayleighValue_eq_inner]
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.val
  change |(⟪v,T v⟫_ℂ).re| ≤ _
  calc
    _ ≤ ‖⟪v,T v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
    _ = _ := by rw [show ‖T‖ = ‖A.val‖ from rfl]; ring

/-- At an extremal unit eigenvector, replacing the vector by a unit net
point loses at most twice the squared distance times the spectral radius. -/
theorem hermitianRayleighValue_abs_sub_eigenvector_le {n : ℕ}
    (A : HermitianMatrix (Fin n)) (i : Fin n) {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hi : ∀ j, |A.property.eigenvalues j| ≤ |A.property.eigenvalues i|) :
    let u := A.property.eigenvectorBasis i
    |hermitianRayleighValue A u - hermitianRayleighValue A v| ≤
      2 * dist u v ^ 2 * |A.property.eigenvalues i| := by
  let u := A.property.eigenvectorBasis i
  let B := |A.property.eigenvalues i|
  have hD : ‖A.val‖ ≤ B := hermitian_opNorm_le_of_eigenvalues A (abs_nonneg _) hi
  change |hermitianRayleighValue A u - hermitianRayleighValue A v| ≤ 2 * dist u v ^ 2 * B
  rw [dist_eq_norm, hermitianRayleighValue_sub_eigenvector A i hv]
  calc
    _ ≤ |A.property.eigenvalues i * ‖u-v‖^2| + |hermitianRayleighValue A (u-v)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (A.property.eigenvalues i * ‖u-v‖^2) (-hermitianRayleighValue A (u-v))
    _ ≤ B * ‖u-v‖^2 + B * ‖u-v‖^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u-v‖)]
      exact add_le_add_right (((abs_hermitianRayleighValue_le_sq_norm A _).trans
        (mul_le_mul_of_nonneg_right hD (sq_nonneg _)))) _
    _ = _ := by ring

/-- A unit sphere net of radius `δ` detects any eigenvalue larger than
`R` with a Rayleigh quotient larger than `(1-2δ²)R` in absolute value. -/
theorem exists_rayleigh_exceeds_of_eigenvalue_exceeds_quadratic {n : ℕ}
    (A : HermitianMatrix (Fin n)) {δ R : ℝ} (hδ : 2*δ^2 < 1)
    {F : Finset (EuclideanSpace ℂ (Fin n))}
    (hUnit : ∀ v ∈ F, ‖v‖ = 1)
    (hCover : ∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 → ∃ v ∈ F, dist u v < δ)
    (hBig : ∃ j : Fin n, R < |A.property.eigenvalues j|) :
    ∃ v ∈ F, (1-2*δ^2)*R < |hermitianRayleighValue A v| := by
  classical
  obtain ⟨j, hj⟩ := hBig
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |A.property.eigenvalues i|) hne
  let B := |A.property.eigenvalues i|
  let u := A.property.eigenvectorBasis i
  have hU : ‖u‖ = 1 := A.property.eigenvectorBasis.orthonormal.1 i
  obtain ⟨v, hv, huv⟩ := hCover u hU
  have hRuv : |hermitianRayleighValue A u - hermitianRayleighValue A v| ≤ 2*δ^2*B := by
    apply (hermitianRayleighValue_abs_sub_eigenvector_le A i (hUnit v hv)
      (fun k => hi k (Finset.mem_univ _))).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg huv.le 2) (by norm_num))
      (abs_nonneg _)
  have hB : R < B := hj.trans_le (hi _ (Finset.mem_univ _))
  have hα : 0 < 1-2*δ^2 := sub_pos.mpr hδ
  have h := abs_add_le (hermitianRayleighValue A u-hermitianRayleighValue A v)
    (hermitianRayleighValue A v)
  rw [sub_add_cancel] at h
  have h' : B ≤ |hermitianRayleighValue A u - hermitianRayleighValue A v| +
      |hermitianRayleighValue A v| := calc
    _ = |hermitianRayleighValue A u| := congrArg abs (hermitianRayleighValue_eigenvector A i).symm
    _ ≤ _ := h
  exact ⟨v,hv,(mul_lt_mul_of_pos_left hB hα).trans_le (by nlinarith only [h',hRuv])⟩

end
end AggarwalHuang
