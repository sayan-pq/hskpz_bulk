import AHMeasureCompat
import Mathlib.LinearAlgebra.UnitaryGroup
import AggarwalHuang.DysonDiscreteLDPUpper
import AggarwalHuang.AiryWatermelonSnapshot
import AggarwalHuang.HermitianEigenvaluePerturbation
import AggarwalHuang.TallRectangleUniformComparison

/-!
# One-Step GUE Pastur Concentration, `ℓ¹` Weyl Contraction, and Gaussian Poincaré

This module supplies the finite-matrix analytical toolkit for the hydrodynamic LDP
lower bound (`DysonDiscreteLDPLower`):

1. **Weyl monotonicity & 5-line `ℓ¹` diagonal contraction (`l1_weyl_hermitian_diagonal`)**:
   for any Hermitian matrix `H` and real diagonal perturbations `d₁, d₂`,
   `∑ i, |λ_i(diag(d₁) + H) - λ_i(diag(d₂) + H)| ≤ ∑ i, |d₁ i - d₂ i|`.
2. **GUE operator-norm tail (`gue_opNorm_tail`)**:
   from `hermitianBridgeEigenMeasure_map_eval` and
   `hermitianBridgeEigenMeasure_snapshot_tail_fifteen_fourths`.
3. **Multidimensional Gaussian IBP & Gaussian Poincaré inequality (`gaussian_poincare_le`)**:
   `Var_γ(f) ≤ E_γ[∑ i, (∂_i f)²]` via orthogonal 2D Gaussian rotation invariance.
4. **GUE resolvent & Pastur self-consistent equation (`gue_resolvent_pastur_bound`)**:
   via the exact GUE basis trace identity `∑ c, E_c * X * E_c = Tr(X) • 1`,
   `gaussian_poincare_le`, and `gaussian_ibp_vec`.
5. **Stieltjes–Perron arctan inversion & `W₁` tail-to-quantile inequality**:
   (`tallTailApprox_of_stieltjes_close`, `l1_monotone_le_of_tallTailApprox`).
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory Matrix
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate InnerProductSpace

noncomputable section

/-! ### Part 1: Weyl monotonicity and 5-line `ℓ¹` diagonal contraction -/

section L1Weyl

open scoped Matrix.Norms.L2Operator

private def weylRankedEigenvalues {n : ℕ} (A : HermitianMatrix (Fin n)) (i : Fin n) : ℝ :=
  sortedEigenvalues A (i.cast (Fintype.card_fin n).symm)

private theorem weylRankedEigenvalues_antitone {n : ℕ} (A : HermitianMatrix (Fin n)) :
    Antitone (weylRankedEigenvalues A) :=
  fun _ _ h => sortedEigenvalues_antitone A (Fin.le_def.mpr (Fin.le_def.mp h))

private def weylRankedEigenvectors {n : ℕ} (A : HermitianMatrix (Fin n)) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  A.property.eigenvectorBasis.reindex e.symm

private theorem weylRankedEigenvectors_eigenvalue {n : ℕ} (A : HermitianMatrix (Fin n)) (i : Fin n) :
    Matrix.toEuclideanLin A.val (weylRankedEigenvectors A i) =
      (weylRankedEigenvalues A i : ℂ) • weylRankedEigenvectors A i := by
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  have h := A.property.mulVec_eigenvectorBasis (e i)
  have hVal : A.property.eigenvalues (e i) = weylRankedEigenvalues A i := by
    simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.trans_apply, Equiv.symm_apply_apply,
      weylRankedEigenvalues, sortedEigenvalues]
    rfl
  rw [hVal] at h
  apply WithLp.ofLp_injective 2
  simpa only [weylRankedEigenvectors, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
    Matrix.toEuclideanLin, LinearEquiv.trans_apply] using! h

private theorem weylRayleigh_sum {n : ℕ} (A : HermitianMatrix (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) :
    hermitianRayleighValue A v =
      ∑ i, weylRankedEigenvalues A i * ‖⟪weylRankedEigenvectors A i, v⟫_ℂ‖ ^ 2 := by
  let b := weylRankedEigenvectors A
  let T := Matrix.toEuclideanLin A.val
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr A.property
  rw [hermitianRayleighValue_eq_inner]
  change (⟪v, T v⟫_ℂ).re = _
  rw [← b.sum_inner_mul_inner, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  have hEigen : T (b i) = (weylRankedEigenvalues A i : ℂ) • b i :=
    weylRankedEigenvectors_eigenvalue A i
  rw [← hT (b i) v, hEigen, inner_smul_left, Complex.conj_ofReal]
  rw [show ⟪v, b i⟫_ℂ * ((weylRankedEigenvalues A i : ℂ) * ⟪b i, v⟫_ℂ) =
      (weylRankedEigenvalues A i : ℂ) * (⟪v, b i⟫_ℂ * ⟪b i, v⟫_ℂ) by ring,
    Complex.re_ofReal_mul]
  congr 1
  change RCLike.re (⟪v, b i⟫_ℂ * ⟪b i, v⟫_ℂ) = ‖⟪b i, v⟫_ℂ‖ ^ 2
  rw [inner_mul_symm_re_eq_norm, norm_mul, ← inner_conj_symm v (b i),
    starRingEnd_apply, norm_star, pow_two]

private theorem exists_unitVector_weyl {n : ℕ}
    (A B : HermitianMatrix (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ v : EuclideanSpace ℂ (Fin (n + 1)), ‖v‖ = 1 ∧
      (∀ j, i < j → ⟪weylRankedEigenvectors A j, v⟫_ℂ = 0) ∧
      ∀ j, j < i → ⟪weylRankedEigenvectors B j, v⟫_ℂ = 0 := by
  let F : EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi fun j =>
      if i.succAbove j < i then (innerSL ℂ (weylRankedEigenvectors B (i.succAbove j))).toLinearMap
      else (innerSL ℂ (weylRankedEigenvectors A (i.succAbove j))).toLinearMap
  have hDim : Module.finrank ℂ (Fin n → ℂ) < Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_pi_fintype]; simp
  obtain ⟨w, hw, hw₀⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hDim)
  let v := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hv : ‖v‖ = 1 := by
    rw [show v = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  have hF : F w = 0 := LinearMap.mem_ker.mp hw
  have hNull (j : Fin n) : (if i.succAbove j < i then
      ⟪weylRankedEigenvectors B (i.succAbove j), w⟫_ℂ
      else ⟪weylRankedEigenvectors A (i.succAbove j), w⟫_ℂ) = 0 := by
    have hh := congrFun hF j
    change ((if i.succAbove j < i then _ else _) : EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] ℂ) w = 0 at hh
    split_ifs at hh ⊢ <;> exact hh
  have hIndex (j : Fin (n + 1)) (hj : j ≠ i) : ∃ k, i.succAbove k = j := by
    change j ∈ range i.succAbove
    rw [Fin.range_succAbove, mem_compl_iff, mem_singleton_iff]; exact hj
  refine ⟨v, hv, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, rfl⟩ := hIndex j (ne_of_gt hj)
    have h := hNull k; rw [if_neg (not_lt_of_ge hj.le)] at h
    simp only [v, inner_smul_right, h, mul_zero]
  · intro j hj
    obtain ⟨k, rfl⟩ := hIndex j (ne_of_lt hj)
    have h := hNull k; rw [if_pos hj] at h
    simp only [v, inner_smul_right, h, mul_zero]

/-- **Weyl monotonicity** for increasingly ordered eigenvalues: if `B ≤ A` in the Loewner
(Rayleigh) order, then `λ_i(B) ≤ λ_i(A)` for every rank `i`. -/
theorem finiteIncreasingEigenvalues_mono_of_rayleigh_le {n : ℕ}
    (B A : HermitianMatrix (Fin n))
    (hRay : ∀ v : EuclideanSpace ℂ (Fin n), hermitianRayleighValue B v ≤ hermitianRayleighValue A v)
    (i : Fin n) :
    finiteIncreasingEigenvalues B i ≤ finiteIncreasingEigenvalues A i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hSort (j : Fin (m + 1)) : weylRankedEigenvalues B j ≤ weylRankedEigenvalues A j := by
      obtain ⟨v, hV, hB, hA⟩ := exists_unitVector_weyl B A j
      have hLow : weylRankedEigenvalues B j ≤ hermitianRayleighValue B v := by
        have hSum := (weylRankedEigenvectors B).sum_sq_norm_inner_right v
        rw [hV, one_pow] at hSum
        rw [weylRayleigh_sum, ← mul_one (weylRankedEigenvalues B j), ← hSum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rcases le_or_gt k j with hk | hk
        · exact mul_le_mul_of_nonneg_right (weylRankedEigenvalues_antitone B hk) (sq_nonneg _)
        · rw [hB k hk, norm_zero, zero_pow (by decide), mul_zero, mul_zero]
      have hHigh : hermitianRayleighValue A v ≤ weylRankedEigenvalues A j := by
        have hSum := (weylRankedEigenvectors A).sum_sq_norm_inner_right v
        rw [hV, one_pow] at hSum
        rw [weylRayleigh_sum, ← mul_one (weylRankedEigenvalues A j), ← hSum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rcases le_or_gt j k with hk | hk
        · exact mul_le_mul_of_nonneg_right (weylRankedEigenvalues_antitone A hk) (sq_nonneg _)
        · rw [hA k hk, norm_zero, zero_pow (by decide), mul_zero, mul_zero]
      exact hLow.trans ((hRay v).trans hHigh)
    have hEq (X : HermitianMatrix (Fin (m + 1))) :
        finiteIncreasingEigenvalues X i = weylRankedEigenvalues X i.rev := by
      simp only [finiteIncreasingEigenvalues, increasingEigenvalues, weylRankedEigenvalues]
      congr 1; apply Fin.ext; simp [Fin.val_rev]
    rw [hEq B, hEq A]
    exact hSort i.rev

/-- The real trace of a Hermitian matrix equals the sum of its increasingly ordered eigenvalues. -/
theorem trace_re_eq_sum_finiteIncreasingEigenvalues {n : ℕ} (A : HermitianMatrix (Fin n)) :
    A.val.trace.re = ∑ i : Fin n, finiteIncreasingEigenvalues A i := by
  obtain ⟨U, hU⟩ := exists_unitary_diagonalize_increasing A
  have hInv : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Unitary.coe_star]; exact Unitary.coe_star_mul_self U
  rw [hU, Matrix.trace_mul_cycle, hInv, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _; exact Complex.ofReal_re _

/-- **5-line `ℓ¹` Weyl diagonal contraction (`l1_weyl_hermitian_diagonal`)**:
for any Hermitian matrix `H` and real diagonals `d₁, d₂ : Fin n → ℝ`,
`∑ i, |λ_i(diag(d₁) + H) - λ_i(diag(d₂) + H)| ≤ ∑ i, |d₁ i - d₂ i|`. -/
theorem l1_weyl_hermitian_diagonal {n : ℕ} (H : HermitianMatrix (Fin n))
    (d₁ d₂ : Fin n → ℝ) :
    let hHerm (d : Fin n → ℝ) : (Matrix.diagonal (fun j => (d j : ℂ)) + H.val).IsHermitian := by
      have hD : (Matrix.diagonal (fun j => (d j : ℂ))).IsHermitian := by
        rw [Matrix.isHermitian_diagonal_iff]; intro j
        rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
      exact hD.add H.property
    ∑ i : Fin n,
      |finiteIncreasingEigenvalues ⟨Matrix.diagonal (fun j => (d₁ j : ℂ)) + H.val, hHerm d₁⟩ i -
       finiteIncreasingEigenvalues ⟨Matrix.diagonal (fun j => (d₂ j : ℂ)) + H.val, hHerm d₂⟩ i| ≤
      ∑ i : Fin n, |d₁ i - d₂ i| := by
  intro hHerm
  let dMax (j : Fin n) : ℝ := max (d₁ j) (d₂ j)
  let A : HermitianMatrix (Fin n) := ⟨Matrix.diagonal (fun j => (d₁ j : ℂ)) + H.val, hHerm d₁⟩
  let B : HermitianMatrix (Fin n) := ⟨Matrix.diagonal (fun j => (d₂ j : ℂ)) + H.val, hHerm d₂⟩
  let C : HermitianMatrix (Fin n) := ⟨Matrix.diagonal (fun j => (dMax j : ℂ)) + H.val, hHerm dMax⟩
  have hRayDiag (u w : Fin n → ℝ) (huw : ∀ j, u j ≤ w j) (v : EuclideanSpace ℂ (Fin n)) :
      hermitianRayleighValue ⟨Matrix.diagonal (fun j => (u j : ℂ)) + H.val, hHerm u⟩ v ≤
        hermitianRayleighValue ⟨Matrix.diagonal (fun j => (w j : ℂ)) + H.val, hHerm w⟩ v := by
    unfold hermitianRayleighValue
    simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    refine add_le_add_left ?_ _
    simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    change ((star (v j)) * ((u j : ℂ) * v j)).re ≤ ((star (v j)) * ((w j : ℂ) * v j)).re
    rw [show star (v j) * ((u j : ℂ) * v j) = (u j : ℂ) * (star (v j) * v j) by ring,
      show star (v j) * ((w j : ℂ) * v j) = (w j : ℂ) * (star (v j) * v j) by ring,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hNN : 0 ≤ (star (v j) * v j).re := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    exact mul_le_mul_of_nonneg_right (huw j) hNN
  have hAC (i : Fin n) : finiteIncreasingEigenvalues A i ≤ finiteIncreasingEigenvalues C i :=
    finiteIncreasingEigenvalues_mono_of_rayleigh_le A C (hRayDiag d₁ dMax fun j => le_max_left _ _) i
  have hBC (i : Fin n) : finiteIncreasingEigenvalues B i ≤ finiteIncreasingEigenvalues C i :=
    finiteIncreasingEigenvalues_mono_of_rayleigh_le B C (hRayDiag d₂ dMax fun j => le_max_right _ _) i
  have hPoint (i : Fin n) :
      |finiteIncreasingEigenvalues A i - finiteIncreasingEigenvalues B i| ≤
        (finiteIncreasingEigenvalues C i - finiteIncreasingEigenvalues A i) +
        (finiteIncreasingEigenvalues C i - finiteIncreasingEigenvalues B i) := by
    rw [abs_le]
    constructor <;> linarith [hAC i, hBC i]
  calc ∑ i : Fin n, |finiteIncreasingEigenvalues A i - finiteIncreasingEigenvalues B i|
      ≤ ∑ i : Fin n, ((finiteIncreasingEigenvalues C i - finiteIncreasingEigenvalues A i) +
          (finiteIncreasingEigenvalues C i - finiteIncreasingEigenvalues B i)) :=
        Finset.sum_le_sum fun i _ => hPoint i
    _ = ((∑ i, finiteIncreasingEigenvalues C i) - (∑ i, finiteIncreasingEigenvalues A i)) +
        ((∑ i, finiteIncreasingEigenvalues C i) - (∑ i, finiteIncreasingEigenvalues B i)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (C.val.trace.re - A.val.trace.re) + (C.val.trace.re - B.val.trace.re) := by
        rw [trace_re_eq_sum_finiteIncreasingEigenvalues C,
          trace_re_eq_sum_finiteIncreasingEigenvalues A,
          trace_re_eq_sum_finiteIncreasingEigenvalues B]
    _ = ∑ i : Fin n, ((dMax i - d₁ i) + (dMax i - d₂ i)) := by
        have hTr (X : Fin n → ℝ) :
            (Matrix.diagonal (fun j => (X j : ℂ)) + H.val).trace.re = (∑ i, X i) + H.val.trace.re := by
          rw [Matrix.trace_add, Complex.add_re, Matrix.trace_diagonal, Complex.re_sum]
          simp only [Complex.ofReal_re]
        change (C.val.trace.re - A.val.trace.re) + (C.val.trace.re - B.val.trace.re) = _
        dsimp only [C, A, B]
        rw [hTr dMax, hTr d₁, hTr d₂]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    _ = ∑ i : Fin n, |d₁ i - d₂ i| := by
        apply Finset.sum_congr rfl; intro i _
        dsimp only [dMax]
        rcases le_total (d₁ i) (d₂ i) with h | h
        · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Coordinate form of `l1_weyl_hermitian_diagonal`. -/
theorem l1_weyl_coordinates_diagonal {n : ℕ} (d₁ d₂ : Fin n → ℝ) (z : HermitianCoordinate n → ℝ) :
    ∑ i : Fin n,
      |finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates d₁ + z)) i -
       finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates d₂ + z)) i| ≤
      ∑ i : Fin n, |d₁ i - d₂ i| := by
  have hEq (d : Fin n → ℝ) :
      hermitianOfCoordinates (diagonalHermitianCoordinates d + z) =
        ⟨Matrix.diagonal (fun j => (d j : ℂ)) + (hermitianOfCoordinates z).val, by
          have hD : (Matrix.diagonal (fun j => (d j : ℂ))).IsHermitian := by
            rw [Matrix.isHermitian_diagonal_iff]; intro j
            rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
          exact hD.add (hermitianOfCoordinates z).property⟩ := by
    apply Subtype.ext
    rw [hermitianOfCoordinates_add, hermitianOfCoordinates_diagonal]
  simpa only [hEq] using l1_weyl_hermitian_diagonal (hermitianOfCoordinates z) d₁ d₂

/-! ### Part 2: GUE operator-norm tail on `standardGaussianVectorMeasure` -/

/-- Exact exponential tail for the operator norm (and largest-magnitude eigenvalue) of a
standard GUE matrix drawn from `standardGaussianVectorMeasure (HermitianCoordinate n)`. -/
theorem gue_opNorm_tail (n : ℕ) :
    standardGaussianVectorMeasure (HermitianCoordinate n)
      {z : HermitianCoordinate n → ℝ |
        (15 / 4 : ℝ) * Real.sqrt (n : ℝ) < ‖(hermitianOfCoordinates z).val‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(761 / 800 : ℝ) * (n : ℝ))) := by
  let tHalf : UnitTime := ⟨1 / 2, by norm_num, by norm_num⟩
  have hScale : bridgeSnapshotScale tHalf = 1 / 2 := by
    unfold bridgeSnapshotScale
    rw [show ((tHalf : ℝ) * (1 - (tHalf : ℝ))) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hScalePos : (0 : ℝ) < bridgeSnapshotScale tHalf := by rw [hScale]; norm_num
  have hSnap := hermitianBridgeEigenMeasure_snapshot_tail_fifteen_fourths n tHalf
  have hMap := hermitianBridgeEigenMeasure_map_eval n tHalf
  let A_eig : Set (Fin (Fintype.card (Fin n)) → ℝ) :=
    {v | bridgeSnapshotScale tHalf * ((15 / 4 : ℝ) * Real.sqrt (n : ℝ)) < ‖v‖}
  have hA_meas : MeasurableSet A_eig :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hMapVal : (hermitianBridgeEigenMeasure n)
      {p | bridgeSnapshotScale tHalf * ((15 / 4 : ℝ) * Real.sqrt (n : ℝ)) < ‖p tHalf‖} =
      (standardGaussianCoordinates (HermitianCoordinate n))
        ((fun z => bridgeSnapshotScale tHalf • sortedEigenvalues (hermitianOfCoordinates z)) ⁻¹' A_eig) := by
    have h1 := Measure.map_apply (continuous_eval_const tHalf).measurable hA_meas (μ := hermitianBridgeEigenMeasure n)
    have h2 := Measure.map_apply
      ((continuous_sortedEigenvalues.comp continuous_hermitianOfCoordinates).const_smul (bridgeSnapshotScale tHalf)).measurable
      hA_meas (μ := standardGaussianCoordinates (HermitianCoordinate n))
    change (hermitianBridgeEigenMeasure n) ((fun f => f tHalf) ⁻¹' A_eig) = _
    rw [← h1, hMap]
    exact h2
  have hSub : {z : HermitianCoordinate n → ℝ |
      (15 / 4 : ℝ) * Real.sqrt (n : ℝ) < ‖(hermitianOfCoordinates z).val‖} ⊆
      (fun z => bridgeSnapshotScale tHalf • sortedEigenvalues (hermitianOfCoordinates z)) ⁻¹' A_eig := by
    intro z hz
    change bridgeSnapshotScale tHalf * ((15 / 4 : ℝ) * Real.sqrt (n : ℝ)) <
      ‖bridgeSnapshotScale tHalf • sortedEigenvalues (hermitianOfCoordinates z)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hScalePos]
    refine mul_lt_mul_of_pos_left ?_ hScalePos
    have hLe : ‖(hermitianOfCoordinates z).val‖ ≤ ‖sortedEigenvalues (hermitianOfCoordinates z)‖ := by
      refine hermitian_opNorm_le_of_eigenvalues (hermitianOfCoordinates z) (norm_nonneg _) fun i => ?_
      let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      have hEv : (hermitianOfCoordinates z).property.eigenvalues i =
          sortedEigenvalues (hermitianOfCoordinates z) (e i) := by
        simp only [Matrix.IsHermitian.eigenvalues, sortedEigenvalues, e, Equiv.apply_symm_apply]
      rw [hEv, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (sortedEigenvalues (hermitianOfCoordinates z)) (e i)
    exact lt_of_lt_of_le hz hLe
  have hStd : standardGaussianVectorMeasure (HermitianCoordinate n) =
      standardGaussianCoordinates (HermitianCoordinate n) := rfl
  rw [hStd]
  exact (measure_mono hSub).trans (by rw [← hMapVal]; exact hSnap)

/-- Each eigenvalue of a Hermitian matrix has magnitude at most its `L²` operator norm. -/
theorem abs_finiteIncreasingEigenvalues_le_opNorm {n : ℕ} (A : HermitianMatrix (Fin n)) (i : Fin n) :
    |finiteIncreasingEigenvalues A i| ≤ ‖A.val‖ := by
  obtain ⟨U, hU⟩ := exists_unitary_diagonalize_increasing A
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun j => (finiteIncreasingEigenvalues A j : ℂ))
  have hNormEq : ‖D‖ = ‖A.val‖ := by
    rw [hU]
    change ‖D‖ = ‖(U : Matrix (Fin n) (Fin n) ℂ) * D * star (U : Matrix (Fin n) (Fin n) ℂ)‖
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [← hNormEq, cstar_norm_def]
  let ei : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i (1 : ℂ)
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hApp : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) D ei : EuclideanSpace ℂ (Fin n)) i =
      (finiteIncreasingEigenvalues A i : ℂ) := by
    change (WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) D ei)) i = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    simp [ei, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  calc |finiteIncreasingEigenvalues A i|
      = ‖(finiteIncreasingEigenvalues A i : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) D ei‖ := by
        rw [← hApp]; exact PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) D‖ * ‖ei‖ :=
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) D).le_opNorm ei
    _ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) D‖ := by rw [hei, mul_one]

/-- Weyl bound on eigenvalues of `diag(d) + r • H(z)` in terms of `sup |d|` and `‖H(z)‖_{op}`. -/
theorem abs_finiteIncreasingEigenvalues_diag_add_le {n : ℕ}
    (d : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r) (z : HermitianCoordinate n → ℝ)
    {R_d R_z : ℝ} (hRd : 0 ≤ R_d) (hd : ∀ i, |d i| ≤ R_d)
    (hz : ‖(hermitianOfCoordinates z).val‖ ≤ R_z) (i : Fin n) :
    |finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates d + r • z)) i| ≤
      R_d + r * R_z := by
  let A := hermitianOfCoordinates (diagonalHermitianCoordinates d + r • z)
  have hWeyl := abs_finiteIncreasingEigenvalues_le_opNorm A i
  have hAdd : A.val = (hermitianOfCoordinates (diagonalHermitianCoordinates d)).val +
      r • (hermitianOfCoordinates z).val := by
    dsimp only [A]
    rw [hermitianOfCoordinates_add, hermitianOfCoordinates_smul]
  have hDiagOp : ‖(hermitianOfCoordinates (diagonalHermitianCoordinates d)).val‖ ≤ R_d := by
    rw [hermitianOfCoordinates_diagonal, cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hRd fun v => ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hRd (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hApp : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (Matrix.diagonal fun l => (d l : ℂ)) v : EuclideanSpace ℂ (Fin n)) j = (d j : ℂ) * v j := by
      change (WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (Matrix.diagonal fun l => (d l : ℂ)) v)) j = _
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    rw [hApp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd j) 2) (sq_nonneg _)
  have hOp : ‖A.val‖ ≤ R_d + r * R_z := by
    rw [hAdd]
    calc ‖(hermitianOfCoordinates (diagonalHermitianCoordinates d)).val +
            r • (hermitianOfCoordinates z).val‖
        ≤ ‖(hermitianOfCoordinates (diagonalHermitianCoordinates d)).val‖ +
            ‖r • (hermitianOfCoordinates z).val‖ := norm_add_le _ _
      _ ≤ R_d + |r| * ‖(hermitianOfCoordinates z).val‖ := by
          refine add_le_add hDiagOp ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R_d + r * R_z := by
          rw [abs_of_nonneg hr]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hz hr) _
  exact hWeyl.trans hOp

end L1Weyl

/-! ### Part 3: Vector Gaussian IBP and Multidimensional Gaussian Poincaré Inequality -/

section GaussianPoincare

/-- Coordinate-wise Gaussian integration by parts on `standardGaussianVectorMeasure ι`:
`∫ z, z i * F z ∂γ = ∫ z, fderiv ℝ F z (Pi.single i 1) ∂γ`. -/
theorem gaussian_ibp_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hCD : ContDiff ℝ 1 F)
    (hB0 : ∀ z, |F z| ≤ C) (hB1 : ∀ z, ‖fderiv ℝ F z‖ ≤ C) (i : ι) :
    (∫ z : ι → ℝ, F z * z i ∂standardGaussianVectorMeasure ι) =
      ∫ z : ι → ℝ, fderiv ℝ F z (Pi.single i (1 : ℝ) : ι → ℝ) ∂standardGaussianVectorMeasure ι := by
  let γ := standardGaussianVectorMeasure ι
  have hContD1 : Continuous (fderiv ℝ F) :=
    (ContDiff.fderiv_right (m := 0) hCD (by norm_num)).continuous
  have hEachAbs (j : ι) : Integrable (fun z : ι → ℝ => |z j|) γ := by
    have hEv := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) j
    have h1 : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) := by
      simpa only [Real.norm_eq_abs, id_eq] using ((memLp_id_gaussianReal 2).integrable one_le_two).norm
    refine ⟨(continuous_abs.comp (continuous_apply j)).aestronglyMeasurable, ?_⟩
    change (∫⁻ z : ι → ℝ, ‖|Function.eval j z|‖ₑ ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) < ⊤
    have hM : Measurable (fun t : ℝ => ‖|t|‖ₑ) := by
      have hEq : (fun t : ℝ => ‖|t|‖ₑ) = fun t : ℝ => ENNReal.ofReal |t| := by
        funext t; rw [Real.enorm_eq_ofReal_abs, abs_abs]
      rw [hEq]; exact continuous_abs.measurable.ennreal_ofReal
    rw [← lintegral_map hM (measurable_pi_apply j), hEv.map_eq]
    exact h1.2
  have hIntL : Integrable (fun z : ι → ℝ => F z * z i) γ := by
    refine ((hEachAbs i).const_mul C).mono'
      (hCD.continuous.mul (continuous_apply i)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hB0 z) (abs_nonneg _)
  have hP1 : ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
    rw [Pi.norm_def]
    have hNN : (Finset.univ.sup fun j : ι => ‖(Pi.single i (1 : ℝ) : ι → ℝ) j‖₊) ≤ 1 :=
      Finset.sup_le fun j _ => by rw [Pi.single_apply]; split_ifs <;> simp
    exact_mod_cast hNN
  have hIntR : Integrable (fun z : ι → ℝ => fderiv ℝ F z (Pi.single i (1 : ℝ) : ι → ℝ)) γ := by
    refine (integrable_const C).mono'
      (hContD1.clm_apply continuous_const).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hB1 z) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hP1 hC).trans (by rw [mul_one])))
  let e : (ι → ℝ) ≃ᵐ ({j : ι // j = i} → ℝ) × ({j : ι // ¬ j = i} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i)
  let e1 : ({j : ι // j = i} → ℝ) ≃ᵐ ℝ :=
    { toFun := fun u => u ⟨i, rfl⟩
      invFun := fun t _ => t
      left_inv := fun u => by funext ⟨j, hj⟩; subst hj; rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_apply _
      measurable_invFun := Measurable.of_eval fun _ => measurable_id }
  let eFull : (ι → ℝ) ≃ᵐ ℝ × ({j : ι // ¬ j = i} → ℝ) :=
    e.trans (e1.prodCongr (MeasurableEquiv.refl _))
  let γRest : Measure ({j : ι // ¬ j = i} → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have hMP : MeasurePreserving eFull γ ((gaussianReal 0 1).prod γRest) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) (fun j => j = i)
    have h2 : MeasurePreserving e1
        (@Measure.pi {j : ι // j = i} (fun _ => ℝ) (Subtype.fintype fun j => j = i) _ (fun _ => gaussianReal 0 1))
        (gaussianReal 0 1) := by
      letI : Fintype {j : ι // j = i} := Subtype.fintype (fun j => j = i)
      exact measurePreserving_eval (fun _ : {j : ι // j = i} => gaussianReal 0 1) ⟨i, rfl⟩
    exact (h2.prod (MeasurePreserving.id γRest)).comp h1
  have hInvApply (t : ℝ) (w : {j : ι // ¬ j = i} → ℝ) (j : ι) :
      eFull.symm (t, w) j = if h : j = i then t else w ⟨j, h⟩ := by
    change (Equiv.piEquivPiSubtypeProd (fun k => k = i) (fun _ : ι => ℝ)).symm (fun _ => t, w) j = _
    by_cases hj : j = i <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
  have hAff (t : ℝ) (w : {j : ι // ¬ j = i} → ℝ) :
      eFull.symm (t, w) = eFull.symm (0, w) + t • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hInvApply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  let gL (p : ℝ × ({j : ι // ¬ j = i} → ℝ)) : ℝ := F (eFull.symm p) * p.1
  let gR (p : ℝ × ({j : ι // ¬ j = i} → ℝ)) : ℝ :=
    fderiv ℝ F (eFull.symm p) (Pi.single i (1 : ℝ) : ι → ℝ)
  have hIntLP : Integrable gL ((gaussianReal 0 1).prod γRest) := by
    have hEq : (fun z => F z * z i) = gL ∘ eFull := by
      funext z; dsimp only [Function.comp_apply, gL]; rw [eFull.symm_apply_apply]; rfl
    rw [hEq] at hIntL
    exact (hMP.integrable_comp_emb eFull.measurableEmbedding).mp hIntL
  have hIntRP : Integrable gR ((gaussianReal 0 1).prod γRest) := by
    have hEq : (fun z => fderiv ℝ F z (Pi.single i (1 : ℝ) : ι → ℝ)) = gR ∘ eFull := by
      funext z; dsimp only [Function.comp_apply, gR]; rw [eFull.symm_apply_apply]
    rw [hEq] at hIntR
    exact (hMP.integrable_comp_emb eFull.measurableEmbedding).mp hIntR
  have hLEq : (∫ z, F z * z i ∂γ) = ∫ w, ∫ t, F (eFull.symm (t, w)) * t ∂gaussianReal 0 1 ∂γRest := by
    have hEq : (fun z => F z * z i) = fun z => gL (eFull z) := by
      funext z; dsimp only [gL]; rw [eFull.symm_apply_apply]; rfl
    rw [hEq, hMP.integral_comp eFull.measurableEmbedding gL]
    exact integral_prod_symm gL hIntLP
  have hREq : (∫ z, fderiv ℝ F z (Pi.single i (1 : ℝ) : ι → ℝ) ∂γ) =
      ∫ w, ∫ t, fderiv ℝ F (eFull.symm (t, w)) (Pi.single i (1 : ℝ) : ι → ℝ) ∂gaussianReal 0 1 ∂γRest := by
    have hEq : (fun z => fderiv ℝ F z (Pi.single i (1 : ℝ) : ι → ℝ)) = fun z => gR (eFull z) := by
      funext z; dsimp only [gR]; rw [eFull.symm_apply_apply]
    rw [hEq, hMP.integral_comp eFull.measurableEmbedding gR]
    exact integral_prod_symm gR hIntRP
  rw [hLEq, hREq]
  apply integral_congr_ae (ae_of_all _ fun w => ?_)
  let fw (t : ℝ) : ℝ := F (eFull.symm (t, w))
  have hfwDeriv (t : ℝ) : HasDerivAt fw (fderiv ℝ F (eFull.symm (t, w)) (Pi.single i (1 : ℝ) : ι → ℝ)) t := by
    have hLin : HasDerivAt (fun u : ℝ => eFull.symm (u, w)) (Pi.single i (1 : ℝ) : ι → ℝ) t := by
      have hEq : (fun u : ℝ => eFull.symm (u, w)) =
          fun u => eFull.symm (0, w) + u • (Pi.single i (1 : ℝ) : ι → ℝ) := funext fun u => hAff u w
      rw [hEq]
      simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)).const_add (eFull.symm (0, w))
    exact ((hCD.differentiable one_ne_zero (eFull.symm (t, w))).hasFDerivAt).comp_hasDerivAt t hLin
  have hfwCD : ContDiff ℝ 1 fw := by
    have hEq : fw = fun t => F (eFull.symm (0, w) + t • (Pi.single i (1 : ℝ) : ι → ℝ)) :=
      funext fun t => by dsimp only [fw]; rw [hAff t w]
    rw [hEq]
    exact hCD.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hfw0 (t : ℝ) : |fw t| ≤ C := hB0 _
  have hfw1 (t : ℝ) : |deriv fw t| ≤ C := by
    rw [(hfwDeriv t).deriv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hB1 _) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hP1 hC).trans (by rw [mul_one])))
  have hIBP := gaussianReal_ibp hC hfwCD hfw0 hfw1
  have hDerivEq : ∀ t, deriv fw t = fderiv ℝ F (eFull.symm (t, w)) (Pi.single i (1 : ℝ) : ι → ℝ) :=
    fun t => (hfwDeriv t).deriv
  simpa only [fw, hDerivEq] using hIBP

set_option maxHeartbeats 1400000 in
/-- 2D standard Gaussian rotation invariance: `(x, y) ↦ (cos θ * x + sin θ * y, -sin θ * x + cos θ * y)`
preserves `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
private theorem measurePreserving_gaussian2D_rot (θ : ℝ) :
    let rot : ℝ × ℝ → ℝ × ℝ := fun p =>
      (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)
    MeasurePreserving rot ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  intro rot
  let rotInv : ℝ × ℝ → ℝ × ℝ := fun p =>
    (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)
  have hSC : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hL : Function.LeftInverse rotInv rot := fun ⟨x, y⟩ => by
    dsimp only [rot, rotInv]
    exact Prod.ext (by linear_combination x * hSC) (by linear_combination y * hSC)
  have hR : Function.RightInverse rotInv rot := fun ⟨x, y⟩ => by
    dsimp only [rot, rotInv]
    exact Prod.ext (by linear_combination x * hSC) (by linear_combination y * hSC)
  let eLin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := rot
      invFun := rotInv
      left_inv := hL
      right_inv := hR
      map_add' := fun p q => by
        dsimp only [rot]
        exact Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
          (by simp only [Prod.fst_add, Prod.snd_add]; ring)
      map_smul' := fun c p => by
        dsimp only [rot, RingHom.id_apply]
        exact Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
          (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) }
  have hDet : LinearMap.det (eLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
    let b2 : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
    have hMat : LinearMap.toMatrix b2 b2 (eLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
        !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [b2, eLin, rot, LinearMap.toMatrix_apply, LinearEquiv.finTwoArrow]
    rw [← LinearMap.det_toMatrix b2, hMat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    nlinarith [hSC]
  have hRotM : Measurable rot := eLin.toContinuousLinearEquiv.continuous.measurable
  have hVol : MeasurePreserving rot volume volume := by
    refine ⟨hRotM, ?_⟩
    ext s hs
    rw [Measure.map_apply hRotM hs]
    have hDetInv : LinearMap.det (eLin.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
      have h1 := LinearMap.det_comp (eLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (eLin.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      simp only [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
        LinearMap.det_id, hDet, one_mul] at h1
      exact h1.symm
    have hPreEq : rot ⁻¹' s = (eLin.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' s := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx => ⟨rot x, hx, hL x⟩, fun ⟨y, hy, hyx⟩ => by
        change rotInv y = x at hyx; rw [← hyx, hR y]; exact hy⟩
    rw [hPreEq]
    have hImg := MeasureTheory.Measure.addHaar_image_linearMap (μ := (volume : Measure (ℝ × ℝ)))
      (eLin.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) s
    rw [hImg, hDetInv, abs_one, ENNReal.ofReal_one, one_mul]
  -- Now compare the product Gaussian density `p(x) p(y)` which depends only on `x² + y²`
  let dens (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2)
  have hDensM : Measurable dens :=
    (((measurable_gaussianPDFReal 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDFReal 0 1).comp measurable_snd)).ennreal_ofReal
  have hProdDens : (gaussianReal 0 1).prod (gaussianReal 0 1) = (volume : Measure (ℝ × ℝ)).withDensity dens := by
    have h1 : gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
      gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [withDensity_apply _ (hs.prod ht), ← lintegral_indicator (hs.prod ht), Measure.volume_eq_prod]
    have hInd : (s ×ˢ t).indicator dens =
        fun p : ℝ × ℝ =>
          s.indicator (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) p.1 *
          t.indicator (fun y => ENNReal.ofReal (gaussianPDFReal 0 1 y)) p.2 := by
      funext ⟨x, y⟩
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;>
        simp [hx, hy, dens, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    rw [hInd, lintegral_prod_mul
      ((measurable_gaussianPDFReal 0 1).ennreal_ofReal.indicator hs).aemeasurable
      ((measurable_gaussianPDFReal 0 1).ennreal_ofReal.indicator ht).aemeasurable,
      lintegral_indicator hs, lintegral_indicator ht, h1, withDensity_apply _ hs, withDensity_apply _ ht]
  have hDensInv (p : ℝ × ℝ) : dens (rot p) = dens p := by
    dsimp only [dens, rot, gaussianPDFReal]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    apply congrArg ENNReal.ofReal
    have hSq : (Real.cos θ * p.1 + Real.sin θ * p.2) ^ 2 + (-Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2 =
        p.1 ^ 2 + p.2 ^ 2 := by nlinarith [hSC]
    calc ((√(2 * Real.pi))⁻¹ * Real.exp (-(Real.cos θ * p.1 + Real.sin θ * p.2) ^ 2 / 2)) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-(-Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2 / 2))
        = (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ *
            Real.exp (-((Real.cos θ * p.1 + Real.sin θ * p.2) ^ 2 +
              (-Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2) / 2) := by
            rw [show -((Real.cos θ * p.1 + Real.sin θ * p.2) ^ 2 +
              (-Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2) / 2 =
              -(Real.cos θ * p.1 + Real.sin θ * p.2) ^ 2 / 2 +
              -(-Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2 / 2 by ring, Real.exp_add]; ring
      _ = (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by rw [hSq]
      _ = _ := by
            rw [show -(p.1 ^ 2 + p.2 ^ 2) / 2 = -p.1 ^ 2 / 2 + -p.2 ^ 2 / 2 by ring, Real.exp_add]; ring
  refine ⟨hRotM, ?_⟩
  rw [hProdDens]
  ext s hs
  rw [Measure.map_apply hRotM hs,
    withDensity_apply _ (hRotM hs),
    withDensity_apply _ hs, ← lintegral_indicator (hRotM hs),
    ← lintegral_indicator hs]
  have hInd : (rot ⁻¹' s).indicator dens = (s.indicator dens) ∘ rot := by
    funext p; rw [Function.comp_apply]
    by_cases hp : rot p ∈ s
    · rw [Set.indicator_of_mem (show p ∈ rot ⁻¹' s from hp), Set.indicator_of_mem hp, hDensInv]
    · rw [Set.indicator_of_notMem (show p ∉ rot ⁻¹' s from hp), Set.indicator_of_notMem hp]
  rw [hInd]
  exact hVol.lintegral_comp_emb eLin.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding (s.indicator dens)

/-- Vector Gaussian rotation invariance on `(Fin m → ℝ) × (Fin m → ℝ)`. -/
private theorem measurePreserving_standardGaussian_rot_fin (θ : ℝ) :
    ∀ m : ℕ,
      let γ := standardGaussianVectorMeasure (Fin m)
      let rot : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) × (Fin m → ℝ) := fun p =>
        (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)
      MeasurePreserving rot (γ.prod γ) (γ.prod γ)
  | 0 => by
      dsimp only
      have hId : (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) =>
          (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)) = id := by
        funext ⟨x, y⟩; exact Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
      rw [hId]; exact MeasurePreserving.id _
  | m + 1 => by
      dsimp only
      let γ1 := standardGaussianVectorMeasure (Fin (m + 1))
      let γm := standardGaussianVectorMeasure (Fin m)
      let e0 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have he0 : MeasurePreserving e0 γ1 ((gaussianReal 0 1).prod γm) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0
      let eSwap : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ≃ᵐ (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) :=
        { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
          invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          measurable_toFun :=
            ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
          measurable_invFun :=
            ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
      have heSwap : MeasurePreserving eSwap
          (((gaussianReal 0 1).prod γm).prod ((gaussianReal 0 1).prod γm))
          (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (γm.prod γm)) := by
        let μ := gaussianReal 0 1
        have h1 := measurePreserving_prodAssoc μ γm (μ.prod γm)
        have h2 := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc γm μ γm).symm MeasurableEquiv.prodAssoc)
        have h3 := (MeasurePreserving.id μ).prod ((Measure.measurePreserving_swap (μ := γm) (ν := μ)).prod (MeasurePreserving.id γm))
        have h4 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ γm γm)
        have h5 := (measurePreserving_prodAssoc μ μ (γm.prod γm)).symm MeasurableEquiv.prodAssoc
        have hC := h5.comp (h4.comp (h3.comp (h2.comp h1)))
        have hEq : (⇑MeasurableEquiv.prodAssoc.symm ∘
            Prod.map id ⇑MeasurableEquiv.prodAssoc ∘
            Prod.map id (Prod.map Prod.swap id) ∘
            Prod.map id ⇑MeasurableEquiv.prodAssoc.symm ∘
            ⇑MeasurableEquiv.prodAssoc) = (eSwap : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) → _) := by
          funext ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
        rwa [hEq] at hC
      let eAll : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ≃ᵐ
          (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) :=
        (e0.prodCongr e0).trans eSwap
      have heAll : MeasurePreserving eAll (γ1.prod γ1)
          (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (γm.prod γm)) :=
        heSwap.comp (he0.prod he0)
      have heAllSymm : MeasurePreserving eAll.symm
          (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (γm.prod γm)) (γ1.prod γ1) :=
        heAll.symm eAll
      let r2 : ℝ × ℝ → ℝ × ℝ := fun p =>
        (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)
      let rm : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) × (Fin m → ℝ) := fun p =>
        (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)
      have hMid : MeasurePreserving (Prod.map r2 rm)
          (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (γm.prod γm))
          (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (γm.prod γm)) :=
        (measurePreserving_gaussian2D_rot θ).prod (measurePreserving_standardGaussian_rot_fin θ m)
      have hComp := heAllSymm.comp (hMid.comp heAll)
      have hEq : (⇑eAll.symm ∘ Prod.map r2 rm ∘ ⇑eAll) = fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
          (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2) := by
        funext ⟨x, y⟩
        apply eAll.injective
        rw [Function.comp_apply, Function.comp_apply, eAll.apply_symm_apply]
        have he0App (u : Fin (m + 1) → ℝ) : e0 u = (u 0, fun j : Fin m => u j.succ) := by
          apply Prod.ext
          · rfl
          · funext j; change u (Fin.succAbove 0 j) = u j.succ; rw [Fin.succAbove_zero]
        apply Prod.ext
        · apply Prod.ext
          · change Real.cos θ * (e0 x).1 + Real.sin θ * (e0 y).1 = (e0 (Real.cos θ • x + Real.sin θ • y)).1
            rw [he0App, he0App, he0App]; simp
          · change -Real.sin θ * (e0 x).1 + Real.cos θ * (e0 y).1 = (e0 ((-Real.sin θ) • x + Real.cos θ • y)).1
            rw [he0App, he0App, he0App]; simp
        · apply Prod.ext
          · funext j
            change (Real.cos θ • (e0 x).2 + Real.sin θ • (e0 y).2) j = (e0 (Real.cos θ • x + Real.sin θ • y)).2 j
            rw [he0App, he0App, he0App]; simp
          · funext j
            change ((-Real.sin θ) • (e0 x).2 + Real.cos θ • (e0 y).2) j = (e0 ((-Real.sin θ) • x + Real.cos θ • y)).2 j
            rw [he0App, he0App, he0App]; simp
      rwa [hEq] at hComp

/-- Vector Gaussian rotation invariance on `(ι → ℝ) × (ι → ℝ)`:
`(x, y) ↦ (cos θ • x + sin θ • y, -sin θ • x + cos θ • y)` preserves `γ.prod γ`. -/
theorem measurePreserving_standardGaussian_rot {ι : Type*} [Fintype ι] (θ : ℝ) :
    let γ := standardGaussianVectorMeasure ι
    let rot : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun p =>
      (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)
    MeasurePreserving rot (γ.prod γ) (γ.prod γ) := by
  intro γ rot
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eFin
  let γFin := standardGaussianVectorMeasure (Fin (Fintype.card ι))
  have hePi : MeasurePreserving ePi γ γFin :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => gaussianReal 0 1) eFin
  let eProd := ePi.prodCongr ePi
  have heProd : MeasurePreserving eProd (γ.prod γ) (γFin.prod γFin) := hePi.prod hePi
  have heProdSymm : MeasurePreserving eProd.symm (γFin.prod γFin) (γ.prod γ) := heProd.symm eProd
  have hComp := heProdSymm.comp ((measurePreserving_standardGaussian_rot_fin θ (Fintype.card ι)).comp heProd)
  have hEq : (⇑eProd.symm ∘
      (fun p : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card ι) → ℝ) =>
        (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)) ∘
      ⇑eProd) = rot := by
    funext ⟨x, y⟩
    apply eProd.injective
    rw [Function.comp_apply, Function.comp_apply, eProd.apply_symm_apply]
    have hApp (u : ι → ℝ) (j : Fin (Fintype.card ι)) : ePi u j = u (eFin.symm j) := by
      have h1 := Equiv.piCongrLeft_apply (fun _ : Fin (Fintype.card ι) => ℝ) eFin u j
      simpa [ePi, MeasurableEquiv.coe_piCongrLeft] using h1
    apply Prod.ext
    · funext j
      change (Real.cos θ • ePi x + Real.sin θ • ePi y) j = ePi (Real.cos θ • x + Real.sin θ • y) j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hApp]
    · funext j
      change ((-Real.sin θ) • ePi x + Real.cos θ • ePi y) j = ePi ((-Real.sin θ) • x + Real.cos θ • y) j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hApp]
  rwa [hEq] at hComp

set_option maxHeartbeats 1800000 in
/-- **Multidimensional Gaussian Poincaré Inequality (`gaussian_poincare_le`)**:
for any `C²` function `f : (ι → ℝ) → ℝ` with globally bounded `0, 1, 2`-th derivatives,
`Var_γ(f) ≤ E_γ[∑ i, (∂_i f)²]`. -/
theorem gaussian_poincare_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hCD : ContDiff ℝ 2 f)
    (hB0 : ∀ x, |f x| ≤ C)
    (hB1 : ∀ x, ‖fderiv ℝ f x‖ ≤ C) :
    let γ := standardGaussianVectorMeasure ι
    (∫ x, (f x - ∫ y, f y ∂γ) ^ 2 ∂γ) ≤
      ∫ x, ∑ i : ι, (fderiv ℝ f x (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2 ∂γ := by
  intro γ
  haveI : IsProbabilityMeasure γ := inferInstance
  haveI : IsProbabilityMeasure (γ.prod γ) := inferInstance
  have hCD1 : ContDiff ℝ 1 (fderiv ℝ f) := ContDiff.fderiv_right (m := 1) hCD (by norm_num)
  have hContF : Continuous f := hCD.continuous
  have hContD1 : Continuous (fderiv ℝ f) := hCD1.continuous
  have hIntF : Integrable f γ :=
    (integrable_const C).mono' hContF.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB0 x)
  have hIntFsq : Integrable (fun x => f x ^ 2) γ :=
    (integrable_const (C ^ 2)).mono' (hContF.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB0 x) 2)
  have hP1 (i : ι) : ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
    rw [Pi.norm_def]
    have hNN : (Finset.univ.sup fun j : ι => ‖(Pi.single i (1 : ℝ) : ι → ℝ) j‖₊) ≤ 1 :=
      Finset.sup_le fun j _ => by rw [Pi.single_apply]; split_ifs <;> simp
    exact_mod_cast hNN
  have hGradBnd (i : ι) (x : ι → ℝ) : |fderiv ℝ f x (Pi.single i (1 : ℝ) : ι → ℝ)| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hB1 x) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (hP1 i) hC).trans (by rw [mul_one])))
  have hIntGradSq (i : ι) : Integrable (fun x => (fderiv ℝ f x (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2) γ :=
    (integrable_const (C ^ 2)).mono'
      ((hContD1.clm_apply continuous_const).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hGradBnd i x) 2)
  -- Norm integrability on `γ`
  have hNormInt : Integrable (fun x : ι → ℝ => ‖x‖) γ := by
    have hEach (i : ι) : Integrable (fun x : ι → ℝ => |x i|) γ := by
      have hEv := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
      have h1 : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) := by
        simpa only [Real.norm_eq_abs, id_eq] using ((memLp_id_gaussianReal 2).integrable one_le_two).norm
      refine ⟨(continuous_abs.comp (continuous_apply i)).aestronglyMeasurable, ?_⟩
      change (∫⁻ z : ι → ℝ, ‖|Function.eval i z|‖ₑ ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) < ⊤
      have hM : Measurable (fun t : ℝ => ‖|t|‖ₑ) := by
        have hEq : (fun t : ℝ => ‖|t|‖ₑ) = fun t : ℝ => ENNReal.ofReal |t| := by
          funext t; rw [Real.enorm_eq_ofReal_abs, abs_abs]
        rw [hEq]; exact continuous_abs.measurable.ennreal_ofReal
      rw [← lintegral_map hM (measurable_pi_apply i), hEv.map_eq]; exact h1.2
    refine (integrable_finsetSum Finset.univ fun i _ => hEach i).mono'
      continuous_norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), Pi.norm_def]
    have hNN : (Finset.univ.sup fun i : ι => ‖z i‖₊) ≤ ∑ i : ι, ‖z i‖₊ :=
      Finset.sup_le fun i _ => Finset.single_le_sum (f := fun j : ι => ‖z j‖₊) (fun _ _ => bot_le) (Finset.mem_univ i)
    have hR : (((Finset.univ.sup fun i : ι => ‖z i‖₊) : ℝ≥0) : ℝ) ≤ ((∑ i : ι, ‖z i‖₊ : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr hNN
    simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using hR
  -- Define interpolation `g(θ) = ∫ f(x) f(cos θ x + sin θ y) d(γ×γ)`
  let rotPoint (θ : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
    Real.cos θ • p.1 + Real.sin θ • p.2
  let rotVelocity (θ : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
    (-Real.sin θ) • p.1 + Real.cos θ • p.2
  let F (θ : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ := f p.1 * f (rotPoint θ p)
  let F' (θ : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
    f p.1 * fderiv ℝ f (rotPoint θ p) (rotVelocity θ p)
  let g (θ : ℝ) : ℝ := ∫ p, F θ p ∂(γ.prod γ)
  let g' (θ : ℝ) : ℝ := ∫ p, F' θ p ∂(γ.prod γ)
  have hPoint (θ : ℝ) : Continuous (rotPoint θ) :=
    (continuous_fst.const_smul (Real.cos θ)).add (continuous_snd.const_smul (Real.sin θ))
  have hVelocity (θ : ℝ) : Continuous (rotVelocity θ) :=
    (continuous_fst.const_smul (-Real.sin θ)).add (continuous_snd.const_smul (Real.cos θ))
  have hDeriv (θ : ℝ) : HasDerivAt g (g' θ) θ := by
    have hDom : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => C ^ 2 * (‖p.1‖ + ‖p.2‖)) (γ.prod γ) :=
      ((hNormInt.comp_fst γ).add (hNormInt.comp_snd γ)).const_mul (C ^ 2)
    have hFCont (φ : ℝ) : Continuous (F φ) :=
      (hContF.comp continuous_fst).mul (hContF.comp (hPoint φ))
    have hFM (φ : ℝ) : AEStronglyMeasurable (F φ) (γ.prod γ) := (hFCont φ).aestronglyMeasurable
    have hFInt : Integrable (F θ) (γ.prod γ) := (integrable_const (C ^ 2)).mono' (hFM θ)
      (ae_of_all _ fun p => by
        simp only [Real.norm_eq_abs, F, abs_mul, sq]
        exact mul_le_mul (hB0 _) (hB0 _) (abs_nonneg _) hC)
    have hF'M : AEStronglyMeasurable (F' θ) (γ.prod γ) :=
      ((hContF.comp continuous_fst).mul
        ((hContD1.comp (hPoint θ)).clm_apply (hVelocity θ))).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Metric.ball_mem_nhds θ zero_lt_one) (Eventually.of_forall hFM) hFInt hF'M
      (ae_of_all _ fun p φ _ => by
        simp only [Real.norm_eq_abs, F', abs_mul]
        have hV : ‖(-Real.sin φ) • p.1 + Real.cos φ • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
          calc ‖(-Real.sin φ) • p.1 + Real.cos φ • p.2‖
              ≤ ‖(-Real.sin φ) • p.1‖ + ‖Real.cos φ • p.2‖ := norm_add_le _ _
            _ = |Real.sin φ| * ‖p.1‖ + |Real.cos φ| * ‖p.2‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
            _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ :=
                add_le_add (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _))
            _ = ‖p.1‖ + ‖p.2‖ := by ring
        have hD : |fderiv ℝ f (Real.cos φ • p.1 + Real.sin φ • p.2) ((-Real.sin φ) • p.1 + Real.cos φ • p.2)| ≤
            C * (‖p.1‖ + ‖p.2‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hB1 _) hV (norm_nonneg _) hC)
        dsimp only [rotPoint, rotVelocity]
        calc |f p.1| * |fderiv ℝ f _ _|
            ≤ C * (C * (‖p.1‖ + ‖p.2‖)) := mul_le_mul (hB0 _) hD (abs_nonneg _) hC
          _ = C ^ 2 * (‖p.1‖ + ‖p.2‖) := by ring)
      hDom
      (ae_of_all _ fun p φ _ => by
        have h1 : HasDerivAt (fun t : ℝ => Real.cos t • p.1 + Real.sin t • p.2)
            ((-Real.sin φ) • p.1 + Real.cos φ • p.2) φ :=
          ((Real.hasDerivAt_cos φ).smul_const p.1).add ((Real.hasDerivAt_sin φ).smul_const p.2)
        have hFD : HasFDerivAt f (fderiv ℝ f (rotPoint φ p)) (rotPoint φ p) :=
          (hCD.differentiable (by norm_num) _).hasFDerivAt
        exact (hFD.comp_hasDerivAt φ h1).const_mul (f p.1))).2
  -- Rewrite `-g' θ` via rotation invariance + `gaussian_ibp_vec`
  have hDerivBound (θ : ℝ) (hSin : 0 ≤ Real.sin θ) :
      -g' θ ≤ Real.sin θ * ∫ x, ∑ i : ι, (fderiv ℝ f x (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2 ∂γ := by
    let rot : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun p =>
      (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)
    let rotInv : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun q =>
      (Real.cos θ • q.1 + (-Real.sin θ) • q.2, Real.sin θ • q.1 + Real.cos θ • q.2)
    have hRotInvFst : Continuous (fun q => (rotInv q).1) :=
      (continuous_fst.const_smul (Real.cos θ)).add (continuous_snd.const_smul (-Real.sin θ))
    have hRotMP := measurePreserving_standardGaussian_rot (ι := ι) θ
    have hSC : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hInvL (p : (ι → ℝ) × (ι → ℝ)) : (rotInv (rot p)).1 = p.1 := by
      funext i; dsimp only [rot, rotInv]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination p.1 i * hSC
    let eRot : ((ι → ℝ) × (ι → ℝ)) ≃ᵐ ((ι → ℝ) × (ι → ℝ)) :=
      { toFun := rot
        invFun := rotInv
        left_inv := fun p => Prod.ext (hInvL p) (by
          funext i; dsimp only [rot, rotInv]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination p.2 i * hSC)
        right_inv := fun q => Prod.ext (by
          funext i; dsimp only [rot, rotInv]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination q.1 i * hSC) (by
          funext i; dsimp only [rot, rotInv]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination q.2 i * hSC)
        measurable_toFun := ((hPoint θ).prodMk (hVelocity θ)).measurable
        measurable_invFun := by
          change Measurable rotInv
          exact (((continuous_fst.const_smul (Real.cos θ)).add (continuous_snd.const_smul (-Real.sin θ))).prodMk
            ((continuous_fst.const_smul (Real.sin θ)).add (continuous_snd.const_smul (Real.cos θ)))).measurable }
    let H (q : (ι → ℝ) × (ι → ℝ)) : ℝ := f (rotInv q).1 * fderiv ℝ f q.1 q.2
    have hEqRot : g' θ = ∫ q, H q ∂(γ.prod γ) := by
      dsimp only [g', F', rotPoint, rotVelocity]
      have h1 : (fun p : (ι → ℝ) × (ι → ℝ) =>
          f p.1 * fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2) ((-Real.sin θ) • p.1 + Real.cos θ • p.2)) =
          fun p => H (eRot p) := by
        funext p
        change f p.1 * fderiv ℝ f (rot p).1 (rot p).2 = f (rotInv (rot p)).1 * fderiv ℝ f (rot p).1 (rot p).2
        rw [hInvL p]
      rw [h1]
      exact hRotMP.integral_comp eRot.measurableEmbedding H
    have hExpand (q : (ι → ℝ) × (ι → ℝ)) :
        H q = ∑ i : ι, (f (rotInv q).1 * fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ)) * q.2 i := by
      dsimp only [H]
      have hq2 : q.2 = ∑ i : ι, q.2 i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => arg 2; arg 2; rw [hq2]
      rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [map_smul, smul_eq_mul]; ring
    have hIntH (i : ι) : Integrable (fun q : (ι → ℝ) × (ι → ℝ) =>
        (f (rotInv q).1 * fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ)) * q.2 i) (γ.prod γ) := by
      refine ((hNormInt.comp_snd γ).const_mul (C ^ 2)).mono'
        (((hContF.comp hRotInvFst).mul
          ((hContD1.comp continuous_fst).clm_apply continuous_const)).mul
            ((continuous_apply i).comp continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hqi : |q.2 i| ≤ ‖q.2‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm q.2 i
      calc |f _| * |fderiv ℝ f _ _| * |q.2 i|
          ≤ C * C * ‖q.2‖ := mul_le_mul (mul_le_mul (hB0 _) (hGradBnd i _) (abs_nonneg _) hC) hqi (abs_nonneg _) (by positivity)
        _ = C ^ 2 * ‖q.2‖ := by ring
    have hIBP_term (i : ι) :
        (∫ q : (ι → ℝ) × (ι → ℝ),
          (f (rotInv q).1 * fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ)) * q.2 i ∂(γ.prod γ)) =
        -(Real.sin θ) * ∫ q : (ι → ℝ) × (ι → ℝ),
          fderiv ℝ f (rotInv q).1 (Pi.single i (1 : ℝ) : ι → ℝ) *
            fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ) ∂(γ.prod γ) := by
      rw [integral_prod _ (hIntH i)]
      have hIntR : Integrable (fun q : (ι → ℝ) × (ι → ℝ) =>
          fderiv ℝ f (rotInv q).1 (Pi.single i (1 : ℝ) : ι → ℝ) *
            fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ)) (γ.prod γ) :=
        (integrable_const (C ^ 2)).mono'
          (((hContD1.comp hRotInvFst).clm_apply
            continuous_const).mul ((hContD1.comp continuous_fst).clm_apply continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun q => by
            rw [Real.norm_eq_abs, abs_mul, sq]
            exact mul_le_mul (hGradBnd i _) (hGradBnd i _) (abs_nonneg _) hC)
      rw [integral_prod _ hIntR, ← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun u => ?_)
      let c := fderiv ℝ f u (Pi.single i (1 : ℝ) : ι → ℝ)
      let Fu (v : ι → ℝ) : ℝ := f (Real.cos θ • u + (-Real.sin θ) • v)
      have hShiftCD : ContDiff ℝ 1 (fun v : ι → ℝ => Real.cos θ • u + (-Real.sin θ) • v) :=
        (contDiff_const : ContDiff ℝ 1 (fun _ : ι → ℝ => Real.cos θ • u)).add
          (ContDiff.const_smul (-Real.sin θ) (contDiff_id : ContDiff ℝ 1 (id : (ι → ℝ) → (ι → ℝ))))
      have hFuCD : ContDiff ℝ 1 Fu :=
        (hCD.of_le (by norm_num)).comp hShiftCD
      have hFuDeriv (v : ι → ℝ) :
          fderiv ℝ Fu v = (-Real.sin θ) • fderiv ℝ f (Real.cos θ • u + (-Real.sin θ) • v) := by
        have hLin : HasFDerivAt (fun w : ι → ℝ => Real.cos θ • u + (-Real.sin θ) • w)
            ((-Real.sin θ) • ContinuousLinearMap.id ℝ (ι → ℝ)) v :=
          ((hasFDerivAt_id v).const_smul (-Real.sin θ)).const_add (Real.cos θ • u)
        have hComp := ((hCD.differentiable (by norm_num) _).hasFDerivAt).comp v hLin
        change fderiv ℝ (f ∘ fun w : ι → ℝ => Real.cos θ • u + (-Real.sin θ) • w) v = _
        rw [hComp.fderiv]; ext w; simp
      have hFuB1 (v : ι → ℝ) : ‖fderiv ℝ Fu v‖ ≤ C := by
        rw [hFuDeriv, norm_smul, Real.norm_eq_abs, abs_neg]
        calc |Real.sin θ| * ‖fderiv ℝ f _‖ ≤ 1 * C := mul_le_mul (Real.abs_sin_le_one _) (hB1 _) (norm_nonneg _) zero_le_one
          _ = C := one_mul C
      have hIBP := gaussian_ibp_vec hC hFuCD (fun v => hB0 _) hFuB1 i
      have hL : (∫ v, (f (rotInv (u, v)).1 * c) * v i ∂γ) = c * ∫ v, Fu v * v i ∂γ := by
        rw [← integral_const_mul]; apply integral_congr_ae (ae_of_all _ fun v => by dsimp only [Fu, rotInv]; ring)
      have hR : (-Real.sin θ) * (∫ v, fderiv ℝ f (rotInv (u, v)).1 (Pi.single i (1 : ℝ) : ι → ℝ) * c ∂γ) =
          c * ∫ v, fderiv ℝ Fu v (Pi.single i (1 : ℝ) : ι → ℝ) ∂γ := by
        rw [← integral_const_mul, ← integral_const_mul]
        apply integral_congr_ae (ae_of_all _ fun v => by
          rw [hFuDeriv]; dsimp only [rotInv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring)
      rw [hL, hR, hIBP]
    have hNegG' : -g' θ = Real.sin θ * ∑ i : ι, ∫ q : (ι → ℝ) × (ι → ℝ),
        fderiv ℝ f (rotInv q).1 (Pi.single i (1 : ℝ) : ι → ℝ) *
          fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ) ∂(γ.prod γ) := by
      rw [hEqRot]
      simp only [hExpand]
      rw [integral_finsetSum Finset.univ fun i _ => hIntH i]
      simp_rw [hIBP_term, neg_mul, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum]
    rw [hNegG', integral_finsetSum Finset.univ fun i _ => hIntGradSq i]
    refine mul_le_mul_of_nonneg_left ?_ hSin
    refine Finset.sum_le_sum fun i _ => ?_
    have hRotNeg := measurePreserving_standardGaussian_rot (ι := ι) (-θ)
    have hFstLaw : (γ.prod γ).map (fun q => (rotInv q).1) = γ := by
      have hEq1 : (fun q : (ι → ℝ) × (ι → ℝ) => (rotInv q).1) =
          Prod.fst ∘ (fun q : (ι → ℝ) × (ι → ℝ) =>
            (Real.cos (-θ) • q.1 + Real.sin (-θ) • q.2, (-Real.sin (-θ)) • q.1 + Real.cos (-θ) • q.2)) := by
        funext q; simp [rotInv, Real.cos_neg, Real.sin_neg]
      rw [hEq1, ← Measure.map_map measurable_fst hRotNeg.measurable, hRotNeg.map_eq, Measure.map_fst_prod]
      simp [measure_univ]; rfl
    have hSqRot : (∫ q : (ι → ℝ) × (ι → ℝ),
        (fderiv ℝ f (rotInv q).1 (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2 ∂(γ.prod γ)) =
        ∫ x, (fderiv ℝ f x (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2 ∂γ := by
      have hC_sq : Continuous (fun x : ι → ℝ => (fderiv ℝ f x (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2) :=
        (hContD1.clm_apply continuous_const).pow 2
      have hMapC : Measurable (fun q : (ι → ℝ) × (ι → ℝ) => (rotInv q).1) :=
        hRotInvFst.measurable
      conv_rhs => rw [← hFstLaw]
      rw [integral_map hMapC.aemeasurable hC_sq.aestronglyMeasurable]
    have hSqFst : (∫ q : (ι → ℝ) × (ι → ℝ),
        (fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2 ∂(γ.prod γ)) =
        ∫ x, (fderiv ℝ f x (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2 ∂γ := by
      rw [integral_prod _ ((hIntGradSq i).comp_fst γ)]
      simp [integral_const, measure_univ]
    have hIntProd : Integrable (fun q : (ι → ℝ) × (ι → ℝ) =>
        fderiv ℝ f (rotInv q).1 (Pi.single i (1 : ℝ) : ι → ℝ) *
          fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ)) (γ.prod γ) :=
      (integrable_const (C ^ 2)).mono'
        (((hContD1.comp hRotInvFst).clm_apply
          continuous_const).mul ((hContD1.comp continuous_fst).clm_apply continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hGradBnd i _) (hGradBnd i _) (abs_nonneg _) hC)
    have hIntSq1 : Integrable (fun q : (ι → ℝ) × (ι → ℝ) =>
        (fderiv ℝ f (rotInv q).1 (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2) (γ.prod γ) :=
      (integrable_const (C ^ 2)).mono'
        (((hContD1.comp hRotInvFst).clm_apply
          continuous_const).pow 2).aestronglyMeasurable
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hGradBnd i _) 2)
    have hIntSq2 : Integrable (fun q : (ι → ℝ) × (ι → ℝ) =>
        (fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2) (γ.prod γ) :=
      (hIntGradSq i).comp_fst γ
    have hAMGM : (∫ q, fderiv ℝ f (rotInv q).1 (Pi.single i (1 : ℝ) : ι → ℝ) *
        fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ) ∂(γ.prod γ)) ≤
        ∫ q, ((1 / 2 : ℝ) * (fderiv ℝ f (rotInv q).1 (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2 +
          (1 / 2 : ℝ) * (fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2) ∂(γ.prod γ) :=
      integral_mono hIntProd ((hIntSq1.const_mul _).add (hIntSq2.const_mul _)) fun q => by
        nlinarith [sq_nonneg (fderiv ℝ f (rotInv q).1 (Pi.single i (1 : ℝ) : ι → ℝ) -
          fderiv ℝ f q.1 (Pi.single i (1 : ℝ) : ι → ℝ))]
    refine hAMGM.trans_eq ?_
    rw [integral_add (hIntSq1.const_mul _) (hIntSq2.const_mul _),
      integral_const_mul, integral_const_mul, hSqRot, hSqFst]; ring
  -- Integrate `-g'` on `[0, π / 2]` via `monotoneOn_of_deriv_nonneg`
  let E : ℝ := ∫ x, ∑ i : ι, (fderiv ℝ f x (Pi.single i (1 : ℝ) : ι → ℝ)) ^ 2 ∂γ
  have hContG : Continuous g := continuous_iff_continuousAt.mpr fun θ => (hDeriv θ).continuousAt
  let aux (θ : ℝ) : ℝ := g θ - E * Real.cos θ
  have hMonoAux : MonotoneOn aux (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (hContG.sub (continuous_const.mul Real.continuous_cos)).continuousOn
      (fun θ _ => ((hDeriv θ).sub ((Real.hasDerivAt_cos θ).const_mul E)).differentiableAt.differentiableWithinAt)
      (fun θ hθ => ?_)
    rw [interior_Icc] at hθ
    have hD : HasDerivAt (fun t => g t - E * Real.cos t) (g' θ - E * (-Real.sin θ)) θ :=
      (hDeriv θ).sub ((Real.hasDerivAt_cos θ).const_mul E)
    change 0 ≤ deriv (fun t => g t - E * Real.cos t) θ
    rw [hD.deriv]
    have hB := hDerivBound θ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos]))
    linarith only [hB]
  have h0Pi : aux 0 ≤ aux (Real.pi / 2) :=
    hMonoAux ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])
  have hg0 : g 0 = ∫ x, f x ^ 2 ∂γ := by
    dsimp only [g, F, rotPoint]
    have hEq : (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * f (Real.cos 0 • p.1 + Real.sin 0 • p.2)) =
        fun p => f p.1 ^ 2 := by funext p; simp [sq]
    rw [hEq, integral_prod _ (hIntFsq.comp_fst γ)]
    simp [integral_const, measure_univ]
  have hgPi : g (Real.pi / 2) = (∫ x, f x ∂γ) ^ 2 := by
    dsimp only [g, F, rotPoint]
    have hEq : (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * f (Real.cos (Real.pi / 2) • p.1 + Real.sin (Real.pi / 2) • p.2)) =
        fun p => f p.1 * f p.2 := by funext p; simp
    rw [hEq, integral_prod _ (hIntF.mul_prod hIntF)]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, sq]
  have hVarEq : (∫ x, (f x - ∫ y, f y ∂γ) ^ 2 ∂γ) = (∫ x, f x ^ 2 ∂γ) - (∫ y, f y ∂γ) ^ 2 := by
    set μ := ∫ y, f y ∂γ
    have hExp : (fun x => (f x - μ) ^ 2) = fun x => (f x ^ 2 - (2 * μ) * f x) + μ ^ 2 := by
      funext x; ring
    have hIntSub : Integrable (fun x => f x ^ 2 - (2 * μ) * f x) γ :=
      hIntFsq.sub (hIntF.const_mul (2 * μ))
    rw [hExp, integral_add hIntSub (integrable_const _),
      integral_sub hIntFsq (hIntF.const_mul (2 * μ)), integral_const_mul, integral_const]
    simp [measure_univ]; ring
  dsimp only [aux] at h0Pi
  rw [Real.cos_zero, Real.cos_pi_div_two, mul_one, mul_zero, sub_zero, hg0, hgPi] at h0Pi
  rw [hVarEq]; linarith only [h0Pi]

end GaussianPoincare

/-! ### Part 4: GUE Basis Trace Identity, Resolvent Bounds, and Pastur Equation -/

section GUEPastur

open scoped Matrix.Norms.L2Operator

/-- Standard GUE coordinate basis matrix `E_c = hermitianOfCoordinates (Pi.single c 1)`. -/
def gueBasisMat {n : ℕ} (c : HermitianCoordinate n) : Matrix (Fin n) (Fin n) ℂ :=
  (hermitianOfCoordinates (Pi.single c (1 : ℝ))).val

theorem gueBasisMat_hermitian {n : ℕ} (c : HermitianCoordinate n) :
    (gueBasisMat c).IsHermitian :=
  (hermitianOfCoordinates (Pi.single c (1 : ℝ))).property

theorem hermitianOfCoordinates_eq_sum_gueBasisMat {n : ℕ} (W : HermitianCoordinate n → ℝ) :
    (hermitianOfCoordinates W).val = ∑ c : HermitianCoordinate n, (W c : ℂ) • gueBasisMat c := by
  have hW : W = ∑ c : HermitianCoordinate n, W c • (Pi.single c (1 : ℝ) : HermitianCoordinate n → ℝ) := by
    funext d; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hW]
  have hLin (s : Finset (HermitianCoordinate n)) :
      (hermitianOfCoordinates (∑ c ∈ s, W c • (Pi.single c (1 : ℝ) : HermitianCoordinate n → ℝ))).val =
        ∑ c ∈ s, (W c : ℂ) • gueBasisMat c := by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      ext i j; simp [hermitianOfCoordinates, upperHemCoords]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hermitianOfCoordinates_add, hermitianOfCoordinates_smul, ih]
      rfl
  exact hLin Finset.univ

private theorem gueBasisMat_inl {n : ℕ} (i a b : Fin n) :
    gueBasisMat (.inl i) a b = if a = i ∧ b = i then 1 else 0 := by
  unfold gueBasisMat hermitianOfCoordinates upperHemCoords
  dsimp only
  rcases lt_trichotomy a b with h | rfl | h
  · rw [dif_pos h]
    have hne : ¬ (a = i ∧ b = i) := fun ⟨h1, h2⟩ => h.ne (h1.trans h2.symm)
    rw [if_neg hne]; simp [Pi.single_apply]
  · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
    by_cases hai : a = i
    · subst hai; simp [Pi.single_apply]
    · simp [Pi.single_apply, hai]
  · rw [dif_neg (not_lt_of_gt h), dif_pos h]
    have hne : ¬ (a = i ∧ b = i) := fun ⟨h1, h2⟩ => h.ne' (h1.trans h2.symm)
    rw [if_neg hne]; simp [Pi.single_apply]

private theorem gueBasisMat_inr_false {n : ℕ} (ij : UpperPair n) (a b : Fin n) :
    gueBasisMat (.inr (ij, false)) a b =
      if (a = ij.val.1 ∧ b = ij.val.2) ∨ (a = ij.val.2 ∧ b = ij.val.1) then
        (1 : ℂ) / (Real.sqrt 2 : ℝ)
      else 0 := by
  unfold gueBasisMat hermitianOfCoordinates upperHemCoords
  dsimp only
  have hSq : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases lt_trichotomy a b with h | rfl | h
  · rw [dif_pos h]
    by_cases hEq : a = ij.val.1 ∧ b = ij.val.2
    · have hSub : (⟨(a, b), h⟩ : UpperPair n) = ij := Subtype.ext (Prod.ext hEq.1 hEq.2)
      rw [if_pos (Or.inl hEq), hSub]; simp [Pi.single_apply]
    · have hNot : ¬ ((a = ij.val.1 ∧ b = ij.val.2) ∨ (a = ij.val.2 ∧ b = ij.val.1)) := by
        rintro (h1 | ⟨h1, h2⟩)
        · exact hEq h1
        · exact lt_asymm h (h1.symm ▸ h2.symm ▸ ij.property)
      have hNe : (⟨(a, b), h⟩ : UpperPair n) ≠ ij := fun he =>
        hEq ⟨congrArg (fun p : UpperPair n => p.val.1) he, congrArg (fun p : UpperPair n => p.val.2) he⟩
      rw [if_neg hNot]; simp [Pi.single_apply, hNe]
  · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
    have hNot : ¬ ((a = ij.val.1 ∧ a = ij.val.2) ∨ (a = ij.val.2 ∧ a = ij.val.1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ij.property.ne (h1.symm.trans h2)
      · exact ij.property.ne (h2.symm.trans h1)
    rw [if_neg hNot]; simp [Pi.single_apply]
  · rw [dif_neg (not_lt_of_gt h), dif_pos h]
    by_cases hEq : a = ij.val.2 ∧ b = ij.val.1
    · have hSub : (⟨(b, a), h⟩ : UpperPair n) = ij := Subtype.ext (Prod.ext hEq.2 hEq.1)
      rw [if_pos (Or.inr hEq), hSub]; simp [Pi.single_apply]
    · have hNot : ¬ ((a = ij.val.1 ∧ b = ij.val.2) ∨ (a = ij.val.2 ∧ b = ij.val.1)) := by
        rintro (⟨h1, h2⟩ | h2)
        · exact lt_asymm h (h1.symm ▸ h2.symm ▸ ij.property)
        · exact hEq h2
      have hNe : (⟨(b, a), h⟩ : UpperPair n) ≠ ij := fun he =>
        hEq ⟨congrArg (fun p : UpperPair n => p.val.2) he, congrArg (fun p : UpperPair n => p.val.1) he⟩
      rw [if_neg hNot]; simp [Pi.single_apply, hNe]

private theorem gueBasisMat_inr_true {n : ℕ} (ij : UpperPair n) (a b : Fin n) :
    gueBasisMat (.inr (ij, true)) a b =
      if a = ij.val.1 ∧ b = ij.val.2 then Complex.I / (Real.sqrt 2 : ℝ)
      else if a = ij.val.2 ∧ b = ij.val.1 then -(Complex.I / (Real.sqrt 2 : ℝ))
      else 0 := by
  unfold gueBasisMat hermitianOfCoordinates upperHemCoords
  dsimp only
  rcases lt_trichotomy a b with h | rfl | h
  · rw [dif_pos h]
    by_cases hEq : a = ij.val.1 ∧ b = ij.val.2
    · have hSub : (⟨(a, b), h⟩ : UpperPair n) = ij := Subtype.ext (Prod.ext hEq.1 hEq.2)
      rw [if_pos hEq, hSub]; simp [Pi.single_apply]
    · have hNot2 : ¬ (a = ij.val.2 ∧ b = ij.val.1) := fun ⟨h1, h2⟩ =>
        lt_asymm h (h1.symm ▸ h2.symm ▸ ij.property)
      have hNe : (⟨(a, b), h⟩ : UpperPair n) ≠ ij := fun he =>
        hEq ⟨congrArg (fun p : UpperPair n => p.val.1) he, congrArg (fun p : UpperPair n => p.val.2) he⟩
      rw [if_neg hEq, if_neg hNot2]; simp [Pi.single_apply, hNe]
  · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
    have h1 : ¬ (a = ij.val.1 ∧ a = ij.val.2) := fun ⟨ha, hb⟩ => ij.property.ne (ha.symm.trans hb)
    have h2 : ¬ (a = ij.val.2 ∧ a = ij.val.1) := fun ⟨ha, hb⟩ => ij.property.ne (hb.symm.trans ha)
    rw [if_neg h1, if_neg h2]; simp [Pi.single_apply]
  · rw [dif_neg (not_lt_of_gt h), dif_pos h]
    have hNot1 : ¬ (a = ij.val.1 ∧ b = ij.val.2) := fun ⟨h1, h2⟩ =>
      lt_asymm h (h1.symm ▸ h2.symm ▸ ij.property)
    rw [if_neg hNot1]
    by_cases hEq : a = ij.val.2 ∧ b = ij.val.1
    · have hSub : (⟨(b, a), h⟩ : UpperPair n) = ij := Subtype.ext (Prod.ext hEq.2 hEq.1)
      rw [if_pos hEq, hSub]; simp [Pi.single_apply, neg_div]
    · have hNe : (⟨(b, a), h⟩ : UpperPair n) ≠ ij := fun he =>
        hEq ⟨congrArg (fun p : UpperPair n => p.val.2) he, congrArg (fun p : UpperPair n => p.val.1) he⟩
      rw [if_neg hEq]; simp [Pi.single_apply, hNe]

/-- **Exact GUE Basis Contraction Identity**: `∑ c, E_c * X * E_c = Tr(X) • 1`. -/
theorem sum_gueBasisMat_mul_mul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (∑ c : HermitianCoordinate n, gueBasisMat c * X * gueBasisMat c) =
      X.trace • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hSq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h2Ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext a b
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  have hDiag : (∑ i : Fin n, (gueBasisMat (.inl i) * X * gueBasisMat (.inl i)) a b) =
      if a = b then X a a else 0 := by
    have hTerm (i : Fin n) : (gueBasisMat (.inl i) * X * gueBasisMat (.inl i)) a b =
        if a = i ∧ b = i then X i i else 0 := by
      simp only [Matrix.mul_apply, gueBasisMat_inl]
      by_cases h : a = i ∧ b = i
      · rcases h with ⟨ha, hb⟩; rw [ha, hb, if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [hki]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k _ hki; simp [hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkb : k = i ∧ b = i
        · have hai : a ≠ i := fun ha => h ⟨ha, hkb.2⟩
          rw [Finset.sum_eq_zero]
          · ring
          · intro l _; simp [hai]
        · rw [if_neg hkb, mul_zero]
    simp_rw [hTerm]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [hia.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)]
  have hPair (ij : UpperPair n) :
      (∑ fl : Bool, (gueBasisMat (.inr (ij, fl)) * X * gueBasisMat (.inr (ij, fl))) a b) =
        if a = b ∧ a = ij.val.1 then X ij.val.2 ij.val.2
        else if a = b ∧ a = ij.val.2 then X ij.val.1 ij.val.1
        else 0 := by
    rw [Fintype.sum_bool]
    have hNe : ij.val.1 ≠ ij.val.2 := ij.property.ne
    let p := ij.val.1; let q := ij.val.2
    have hpq : p ≠ q := hNe
    have hF : (gueBasisMat (.inr (ij, false)) * X * gueBasisMat (.inr (ij, false))) a b =
        ((if a = p then X q b else 0) + (if a = q then X p b else 0)) * 0 +
        (if a = p ∧ b = q then X q p / 2 else 0) +
        (if a = p ∧ b = p then X q q / 2 else 0) +
        (if a = q ∧ b = p then X p q / 2 else 0) +
        (if a = q ∧ b = q then X p p / 2 else 0) := by
      simp only [mul_zero, zero_add]
      have hMulL (x y : Fin n) : (gueBasisMat (.inr (ij, false)) * X) x y =
          (if x = p then X q y / (Real.sqrt 2 : ℝ) else 0) +
          (if x = q then X p y / (Real.sqrt 2 : ℝ) else 0) := by
        rw [Matrix.mul_apply]
        have hSum : ∀ k : Fin n, gueBasisMat (.inr (ij, false)) x k * X k y =
            (if x = p ∧ k = q then X q y / (Real.sqrt 2 : ℝ) else 0) +
            (if x = q ∧ k = p then X p y / (Real.sqrt 2 : ℝ) else 0) := fun k => by
          rw [gueBasisMat_inr_false]
          by_cases h1 : x = p ∧ k = q
          · have h2 : ¬ (x = q ∧ k = p) := fun ⟨hx, _⟩ => hNe (h1.1.symm.trans hx)
            rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, h1.2]; ring
          · by_cases h2 : x = q ∧ k = p
            · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, h2.2]; ring
            · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]; ring
        simp_rw [hSum, Finset.sum_add_distrib]
        congr 1
        · by_cases hx : x = p
          · rw [if_pos hx, Finset.sum_eq_single q]
            · simp [hx]
            · intro k _ hkq; simp [hkq]
            · intro h; exact absurd (Finset.mem_univ q) h
          · rw [if_neg hx]; exact Finset.sum_eq_zero fun k _ => by simp [hx]
        · by_cases hx : x = q
          · rw [if_pos hx, Finset.sum_eq_single p]
            · simp [hx]
            · intro k _ hkp; simp [hkp]
            · intro h; exact absurd (Finset.mem_univ p) h
          · rw [if_neg hx]; exact Finset.sum_eq_zero fun k _ => by simp [hx]
      rw [Matrix.mul_apply]
      have hTerm (k : Fin n) : (gueBasisMat (.inr (ij, false)) * X) a k * gueBasisMat (.inr (ij, false)) k b =
          (if k = p ∧ b = q then ((if a = p then X q p else 0) + (if a = q then X p p else 0)) / 2 else 0) +
          (if k = q ∧ b = p then ((if a = p then X q q else 0) + (if a = q then X p q else 0)) / 2 else 0) := by
        rw [hMulL, gueBasisMat_inr_false]
        by_cases h1 : k = p ∧ b = q
        · have h2 : ¬ (k = q ∧ b = p) := fun ⟨hk, _⟩ => hNe (h1.1.symm.trans hk)
          rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, h1.1, add_zero]
          by_cases ha1 : a = p
          · have ha2 : a ≠ q := fun h => hpq (ha1.symm.trans h)
            simp only [ha1, ha2, hpq, hpq.symm, ↓reduceIte, add_zero]; field_simp [h2Ne]; rw [hSq2]
          · by_cases ha2 : a = q
            · simp only [ha1, ha2, hpq, hpq.symm, ↓reduceIte, zero_add]; field_simp [h2Ne]; rw [hSq2]
            · simp [ha1, ha2]
        · by_cases h2 : k = q ∧ b = p
          · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, h2.1, zero_add]
            by_cases ha1 : a = p
            · have ha2 : a ≠ q := fun h => hpq (ha1.symm.trans h)
              simp only [ha1, ha2, hpq, hpq.symm, ↓reduceIte, add_zero]; field_simp [h2Ne]; rw [hSq2]
            · by_cases ha2 : a = q
              · simp only [ha1, ha2, hpq, hpq.symm, ↓reduceIte, zero_add]; field_simp [h2Ne]; rw [hSq2]
              · simp [ha1, ha2]
          · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]; ring
      simp_rw [hTerm, Finset.sum_add_distrib]
      have hS1 : (∑ k : Fin n, if k = p ∧ b = q then ((if a = p then X q p else 0) + (if a = q then X p p else 0)) / 2 else 0) =
          (if a = p ∧ b = q then X q p / 2 else 0) + (if a = q ∧ b = q then X p p / 2 else 0) := by
        rw [Finset.sum_eq_single p]
        · by_cases hb : b = q
          · by_cases ha1 : a = p
            · have ha2 : a ≠ q := fun h => hpq (ha1.symm.trans h)
              simp [hb, ha1, ha2, hpq, hpq.symm]
            · by_cases ha2 : a = q <;> simp [hb, ha1, ha2, hpq, hpq.symm]
          · simp [hb]
        · intro k _ hkp; simp [hkp]
        · intro h; exact absurd (Finset.mem_univ p) h
      have hS2 : (∑ k : Fin n, if k = q ∧ b = p then ((if a = p then X q q else 0) + (if a = q then X p q else 0)) / 2 else 0) =
          (if a = p ∧ b = p then X q q / 2 else 0) + (if a = q ∧ b = p then X p q / 2 else 0) := by
        rw [Finset.sum_eq_single q]
        · by_cases hb : b = p
          · by_cases ha1 : a = p
            · have ha2 : a ≠ q := fun h => hpq (ha1.symm.trans h)
              simp [hb, ha1, ha2, hpq, hpq.symm]
            · by_cases ha2 : a = q <;> simp [hb, ha1, ha2, hpq, hpq.symm]
          · simp [hb]
        · intro k _ hkq; simp [hkq]
        · intro h; exact absurd (Finset.mem_univ q) h
      rw [hS1, hS2]; ring
    have hT : (gueBasisMat (.inr (ij, true)) * X * gueBasisMat (.inr (ij, true))) a b =
        -(if a = p ∧ b = q then X q p / 2 else 0) +
        (if a = p ∧ b = p then X q q / 2 else 0) -
        (if a = q ∧ b = p then X p q / 2 else 0) +
        (if a = q ∧ b = q then X p p / 2 else 0) := by
      have hMulL (x y : Fin n) : (gueBasisMat (.inr (ij, true)) * X) x y =
          (if x = p then Complex.I * X q y / (Real.sqrt 2 : ℝ) else 0) -
          (if x = q then Complex.I * X p y / (Real.sqrt 2 : ℝ) else 0) := by
        rw [Matrix.mul_apply]
        have hSum : ∀ k : Fin n, gueBasisMat (.inr (ij, true)) x k * X k y =
            (if x = p ∧ k = q then Complex.I * X q y / (Real.sqrt 2 : ℝ) else 0) -
            (if x = q ∧ k = p then Complex.I * X p y / (Real.sqrt 2 : ℝ) else 0) := fun k => by
          rw [gueBasisMat_inr_true]
          by_cases h1 : x = p ∧ k = q
          · have h2 : ¬ (x = q ∧ k = p) := fun ⟨hx, _⟩ => hNe (h1.1.symm.trans hx)
            rw [if_pos h1, if_pos h1, if_neg h2, h1.2]; ring
          · by_cases h2 : x = q ∧ k = p
            · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, h2.2]; ring
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
        simp_rw [hSum, Finset.sum_sub_distrib]
        congr 1
        · by_cases hx : x = p
          · rw [if_pos hx, Finset.sum_eq_single q]
            · simp [hx]
            · intro k _ hkq; simp [hkq]
            · intro h; exact absurd (Finset.mem_univ q) h
          · rw [if_neg hx]; exact Finset.sum_eq_zero fun k _ => by simp [hx]
        · by_cases hx : x = q
          · rw [if_pos hx, Finset.sum_eq_single p]
            · simp [hx]
            · intro k _ hkp; simp [hkp]
            · intro h; exact absurd (Finset.mem_univ p) h
          · rw [if_neg hx]; exact Finset.sum_eq_zero fun k _ => by simp [hx]
      rw [Matrix.mul_apply]
      have hTerm (k : Fin n) : (gueBasisMat (.inr (ij, true)) * X) a k * gueBasisMat (.inr (ij, true)) k b =
          (if k = p ∧ b = q then (-(if a = p then X q p else 0) + (if a = q then X p p else 0)) / 2 else 0) +
          (if k = q ∧ b = p then ((if a = p then X q q else 0) - (if a = q then X p q else 0)) / 2 else 0) := by
        rw [hMulL, gueBasisMat_inr_true]
        by_cases h1 : k = p ∧ b = q
        · have h2 : ¬ (k = q ∧ b = p) := fun ⟨hk, _⟩ => hNe (h1.1.symm.trans hk)
          rw [if_pos h1, if_pos h1, if_neg h2, h1.1, add_zero]
          by_cases ha1 : a = p
          · have ha2 : a ≠ q := fun h => hpq (ha1.symm.trans h)
            simp only [ha1, ha2, hpq, hpq.symm, ↓reduceIte, sub_zero, add_zero]
            field_simp [h2Ne]; rw [hSq2]; ring_nf; rw [Complex.I_sq]; ring
          · by_cases ha2 : a = q
            · simp only [ha1, ha2, hpq, hpq.symm, ↓reduceIte, zero_sub, neg_zero, zero_add]
              field_simp [h2Ne]; rw [hSq2]; ring_nf; rw [Complex.I_sq]; ring
            · simp [ha1, ha2]
        · by_cases h2 : k = q ∧ b = p
          · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, h2.1, zero_add]
            by_cases ha1 : a = p
            · have ha2 : a ≠ q := fun h => hpq (ha1.symm.trans h)
              simp only [ha1, ha2, hpq, hpq.symm, ↓reduceIte, sub_zero]
              field_simp [h2Ne]; rw [hSq2]; ring_nf; rw [Complex.I_sq]; ring
            · by_cases ha2 : a = q
              · simp only [ha1, ha2, hpq, hpq.symm, ↓reduceIte, zero_sub]
                field_simp [h2Ne]; rw [hSq2]; ring_nf; rw [Complex.I_sq]; ring
              · simp [ha1, ha2]
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
      simp_rw [hTerm, Finset.sum_add_distrib]
      have hS1 : (∑ k : Fin n, if k = p ∧ b = q then (-(if a = p then X q p else 0) + (if a = q then X p p else 0)) / 2 else 0) =
          -(if a = p ∧ b = q then X q p / 2 else 0) + (if a = q ∧ b = q then X p p / 2 else 0) := by
        rw [Finset.sum_eq_single p]
        · by_cases hb : b = q
          · by_cases ha1 : a = p
            · have ha2 : a ≠ q := fun h => hpq (ha1.symm.trans h)
              simp [hb, ha1, ha2, hpq, hpq.symm, neg_div]
            · by_cases ha2 : a = q <;> simp [hb, ha1, ha2, hpq, hpq.symm]
          · simp [hb]
        · intro k _ hkp; simp [hkp]
        · intro h; exact absurd (Finset.mem_univ p) h
      have hS2 : (∑ k : Fin n, if k = q ∧ b = p then ((if a = p then X q q else 0) - (if a = q then X p q else 0)) / 2 else 0) =
          (if a = p ∧ b = p then X q q / 2 else 0) - (if a = q ∧ b = p then X p q / 2 else 0) := by
        rw [Finset.sum_eq_single q]
        · by_cases hb : b = p
          · by_cases ha1 : a = p
            · have ha2 : a ≠ q := fun h => hpq (ha1.symm.trans h)
              simp [hb, ha1, ha2, hpq, hpq.symm]
            · by_cases ha2 : a = q <;> simp [hb, ha1, ha2, hpq, hpq.symm, neg_div]
          · simp [hb]
        · intro k _ hkq; simp [hkq]
        · intro h; exact absurd (Finset.mem_univ q) h
      rw [hS1, hS2]; ring
    rw [hF, hT]
    by_cases hab : a = b
    · subst hab
      by_cases ha1 : a = p
      · have ha2 : a ≠ q := fun h => hpq (ha1.symm.trans h)
        simp only [ha1, ha2, hpq, hpq.symm, and_self, and_false, false_and, true_and, and_true,
          ↓reduceIte, mul_zero, zero_add, add_zero, sub_zero, neg_zero]
        have hEq1 : p = ij.val.1 := rfl
        simp only [hEq1, ↓reduceIte]; change X q q / 2 + X q q / 2 = X q q; ring
      · by_cases ha2 : a = q
        · simp only [ha1, ha2, hpq, hpq.symm, and_self, and_false, false_and, true_and, and_true,
            ↓reduceIte, mul_zero, zero_add, add_zero, sub_zero, neg_zero]
          dsimp only [p, q]
          simp only [hNe.symm, ↓reduceIte]; ring
        · simp [ha1, ha2, p, q]
    · have h1 : ¬ (a = p ∧ b = p) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
      have h2 : ¬ (a = q ∧ b = q) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
      simp only [hab, false_and, ↓reduceIte, h1, h2, mul_zero, zero_add]
      ring
  rw [hDiag]
  simp_rw [hPair]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl, smul_eq_mul, mul_one, Matrix.trace]
    simp_rw [Matrix.diag_apply]
    have hSplit : (∑ ij : UpperPair n,
        (if a = a ∧ a = ij.val.1 then X ij.val.2 ij.val.2
         else if a = a ∧ a = ij.val.2 then X ij.val.1 ij.val.1 else 0)) =
        ∑ k ∈ Finset.univ.erase a, X k k := by
      have hBi : (∑ ij : UpperPair n,
          (if a = ij.val.1 then X ij.val.2 ij.val.2 else if a = ij.val.2 then X ij.val.1 ij.val.1 else 0)) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => a < k), X k k) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => k < a), X k k) := by
        have hEq : (∑ ij : UpperPair n,
            (if a = ij.val.1 then X ij.val.2 ij.val.2 else if a = ij.val.2 then X ij.val.1 ij.val.1 else 0)) =
            (∑ ij : UpperPair n, if a = ij.val.1 then X ij.val.2 ij.val.2 else 0) +
            (∑ ij : UpperPair n, if a = ij.val.2 then X ij.val.1 ij.val.1 else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro ij _
          by_cases h1 : a = ij.val.1
          · have h2 : a ≠ ij.val.2 := fun h => ij.property.ne (h1.symm.trans h)
            simp [h1, h2, ij.property.ne]
          · simp [h1]
        rw [hEq]
        congr 1
        · rw [← Finset.sum_filter]
          refine Finset.sum_nbij (fun ij : UpperPair n => ij.val.2)
            (fun ij hij => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
              rw [hij]; exact ij.property)
            (fun u hu v hv huv => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
              exact Subtype.ext (Prod.ext (hu.symm.trans hv) huv))
            (fun k hk => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact ⟨⟨(a, k), hk⟩, by simp, rfl⟩)
            (fun _ _ => rfl)
        · rw [← Finset.sum_filter]
          refine Finset.sum_nbij (fun ij : UpperPair n => ij.val.1)
            (fun ij hij => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
              rw [hij]; exact ij.property)
            (fun u hu v hv huv => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
              exact Subtype.ext (Prod.ext huv (hu.symm.trans hv)))
            (fun k hk => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact ⟨⟨(k, a), hk⟩, by simp, rfl⟩)
            (fun _ _ => rfl)
      simp only [true_and]
      rw [hBi, ← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        exact ⟨fun h => by rcases h with h | h; exact h.ne'; exact h.ne, fun h => (lt_or_gt_of_ne h).symm⟩
      · rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
    have hSplit' : (∑ ij : UpperPair n,
        (if True ∧ a = ij.val.1 then X ij.val.2 ij.val.2
         else if True ∧ a = ij.val.2 then X ij.val.1 ij.val.1 else 0)) =
        ∑ k ∈ Finset.univ.erase a, X k k := by
      simpa only [true_and] using hSplit
    rw [hSplit', Finset.add_sum_erase Finset.univ (fun k => X k k) (Finset.mem_univ a)]
  · simp [hab]

/-- **Exact GUE Basis Hilbert–Schmidt Parseval Identity**:
`∑ c, ‖(A * E_c).trace‖² = ∑ i, ∑ j, ‖A i j‖²`. -/
theorem sum_norm_sq_trace_mul_gueBasisMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ c : HermitianCoordinate n, ‖(A * gueBasisMat c).trace‖ ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hDiag (i : Fin n) : (A * gueBasisMat (.inl i)).trace = A i i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gueBasisMat_inl]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ => by simp [hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hFalse (ij : UpperPair n) :
      (A * gueBasisMat (.inr (ij, false))).trace =
        (A ij.val.2 ij.val.1 + A ij.val.1 ij.val.2) / (Real.sqrt 2 : ℝ) := by
    have hNe : ij.val.1 ≠ ij.val.2 := ij.property.ne
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gueBasisMat_inr_false]
    have hRow (a : Fin n) :
        (∑ k : Fin n, A a k * (if (k = ij.val.1 ∧ a = ij.val.2) ∨ (k = ij.val.2 ∧ a = ij.val.1)
          then (1 : ℂ) / (Real.sqrt 2 : ℝ) else 0)) =
        (if a = ij.val.2 then A ij.val.2 ij.val.1 / (Real.sqrt 2 : ℝ) else 0) +
        (if a = ij.val.1 then A ij.val.1 ij.val.2 / (Real.sqrt 2 : ℝ) else 0) := by
      by_cases h1 : a = ij.val.2
      · subst h1
        rw [if_pos rfl, if_neg hNe.symm, add_zero, Finset.sum_eq_single ij.val.1]
        · simp [div_eq_mul_inv]
        · intro k _ hkp; simp [hkp, hNe.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h2 : a = ij.val.1
        · subst h2
          rw [if_neg hNe, if_pos rfl, zero_add, Finset.sum_eq_single ij.val.2]
          · simp [div_eq_mul_inv]
          · intro k _ hkq; simp [hkq, hNe]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg h1, if_neg h2, add_zero]
          exact Finset.sum_eq_zero fun k _ => by simp [h1, h2]
    simp_rw [hRow, Finset.sum_add_distrib]
    simp [add_div]
  have hTrue (ij : UpperPair n) :
      (A * gueBasisMat (.inr (ij, true))).trace =
        Complex.I * (A ij.val.2 ij.val.1 - A ij.val.1 ij.val.2) / (Real.sqrt 2 : ℝ) := by
    have hNe : ij.val.1 ≠ ij.val.2 := ij.property.ne
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gueBasisMat_inr_true]
    have hRow (a : Fin n) :
        (∑ k : Fin n, A a k * (if k = ij.val.1 ∧ a = ij.val.2 then Complex.I / (Real.sqrt 2 : ℝ)
          else if k = ij.val.2 ∧ a = ij.val.1 then -(Complex.I / (Real.sqrt 2 : ℝ)) else 0)) =
        (if a = ij.val.2 then Complex.I * A ij.val.2 ij.val.1 / (Real.sqrt 2 : ℝ) else 0) -
        (if a = ij.val.1 then Complex.I * A ij.val.1 ij.val.2 / (Real.sqrt 2 : ℝ) else 0) := by
      by_cases h1 : a = ij.val.2
      · subst h1
        rw [if_pos rfl, if_neg hNe.symm, sub_zero, Finset.sum_eq_single ij.val.1]
        · simp; ring
        · intro k _ hkp; simp [hkp, hNe.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h2 : a = ij.val.1
        · subst h2
          rw [if_neg hNe, if_pos rfl, zero_sub, Finset.sum_eq_single ij.val.2]
          · simp [hNe]; ring
          · intro k _ hkq; simp [hkq, hNe]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg h1, if_neg h2, sub_zero]
          exact Finset.sum_eq_zero fun k _ => by simp [h1, h2]
    simp_rw [hRow, Finset.sum_sub_distrib]
    simp; ring
  have hPar (u v : ℂ) :
      ‖(u + v) / (Real.sqrt 2 : ℝ)‖ ^ 2 + ‖Complex.I * (u - v) / (Real.sqrt 2 : ℝ)‖ ^ 2 =
        ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hSq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), div_pow, hSq2]
    rw [← add_div, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, Complex.normSq_sub]
    ring
  have hPairPar (ij : UpperPair n) :
      (∑ fl : Bool, ‖(A * gueBasisMat (.inr (ij, fl))).trace‖ ^ 2) =
        ‖A ij.val.2 ij.val.1‖ ^ 2 + ‖A ij.val.1 ij.val.2‖ ^ 2 := by
    rw [Fintype.sum_bool, hTrue, hFalse, add_comm]
    exact hPar (A ij.val.2 ij.val.1) (A ij.val.1 ij.val.2)
  simp_rw [hDiag, hPairPar]
  -- Partition `Fin n × Fin n` into diagonal + upper + lower
  have hPart (i : Fin n) : (∑ j : Fin n, ‖A i j‖ ^ 2) =
      ‖A i i‖ ^ 2 + (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ‖A i j‖ ^ 2) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), ‖A i j‖ ^ 2) := by
    have hU : (Finset.univ : Finset (Fin n)) =
        ({i} ∪ Finset.univ.filter (fun j => i < j)) ∪ Finset.univ.filter (fun j => j < i) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h
    have hD1 : Disjoint ({i} : Finset (Fin n)) (Finset.univ.filter fun j => i < j) := by
      simp [Finset.disjoint_singleton_left]
    have hD2 : Disjoint ({i} ∪ Finset.univ.filter fun j => i < j) (Finset.univ.filter fun j => j < i) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hj1 hj2
      rcases hj1 with rfl | hlt
      · exact lt_irrefl _ hj2.2
      · exact lt_asymm hlt.2 hj2.2
    conv_lhs => rw [hU]
    rw [Finset.sum_union hD2, Finset.sum_union hD1, Finset.sum_singleton]
  simp_rw [hPart, Finset.sum_add_distrib]
  have hUp : (∑ ij : UpperPair n, ‖A ij.val.1 ij.val.2‖ ^ 2) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ‖A i j‖ ^ 2 := by
    have h1 : (∑ ij : UpperPair n, ‖A ij.val.1 ij.val.2‖ ^ 2) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), ‖A p.1 p.2‖ ^ 2 :=
      Finset.sum_nbij (fun ij : UpperPair n => ij.val)
        (fun ij _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
  have hLo : (∑ ij : UpperPair n, ‖A ij.val.2 ij.val.1‖ ^ 2) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), ‖A i j‖ ^ 2 := by
    have h1 : (∑ ij : UpperPair n, ‖A ij.val.2 ij.val.1‖ ^ 2) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1), ‖A p.1 p.2‖ ^ 2 :=
      Finset.sum_nbij (fun ij : UpperPair n => (ij.val.2, ij.val.1))
        (fun ij _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij.property⟩)
        (fun _ _ _ _ h => Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
        (fun p hp => ⟨⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
  rw [hLo, hUp]; ring

/-- The deformed GUE Hermitian matrix `diag(d) + s • H(W)`. -/
def gueDeformedHermitian {n : ℕ} (d : Fin n → ℝ) (s : ℝ) (W : HermitianCoordinate n → ℝ) :
    HermitianMatrix (Fin n) :=
  hermitianOfCoordinates (diagonalHermitianCoordinates d + s • W)

theorem gueDeformedHermitian_val {n : ℕ} (d : Fin n → ℝ) (s : ℝ) (W : HermitianCoordinate n → ℝ) :
    (gueDeformedHermitian d s W).val =
      Matrix.diagonal (fun i => (d i : ℂ)) + (s : ℂ) • (hermitianOfCoordinates W).val := by
  unfold gueDeformedHermitian
  rw [hermitianOfCoordinates_add, hermitianOfCoordinates_diagonal, hermitianOfCoordinates_smul]
  rfl

/-- Resolvent `(z • 1 - (diag(d) + s • H(W)))⁻¹` on the open upper half-plane `z.im > 0`. -/
def gueResolvent {n : ℕ} (d : Fin n → ℝ) (s : ℝ) (z : ℂ) (W : HermitianCoordinate n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val)⁻¹

theorem gueResolvent_spectral {n : ℕ} (d : Fin n → ℝ) (s : ℝ) {z : ℂ} (hz : 0 < z.im)
    (W : HermitianCoordinate n → ℝ) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      let lam := finiteIncreasingEigenvalues (gueDeformedHermitian d s W)
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val) * gueResolvent d s z W = 1 ∧
      gueResolvent d s z W * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val) = 1 ∧
      gueResolvent d s z W =
        (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (z - (lam i : ℂ))⁻¹) *
          star (U : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨U, hU⟩ := exists_unitary_diagonalize_increasing (gueDeformedHermitian d s W)
  let u : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ)
  let lam := finiteIncreasingEigenvalues (gueDeformedHermitian d s W)
  have hU1 : u * star u = 1 := by dsimp only [u]; rw [← Unitary.coe_star]; exact Unitary.coe_mul_star_self U
  have hU2 : star u * u = 1 := by dsimp only [u]; rw [← Unitary.coe_star]; exact Unitary.coe_star_mul_self U
  have hNe (i : Fin n) : z - (lam i : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => z - (lam i : ℂ))
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (z - (lam i : ℂ))⁻¹)
  have hDD : D * Dinv = 1 := by
    dsimp only [D, Dinv]; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hNe i)]
    · simp [hij]
  have hDinvD : Dinv * D = 1 := by
    dsimp only [D, Dinv]; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hNe i)]
    · simp [hij]
  have hSub : z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val =
      u * D * star u := by
    rw [hU]
    have h1 : z • (1 : Matrix (Fin n) (Fin n) ℂ) = u * Matrix.diagonal (fun _ => z) * star u := by
      have hDZ : Matrix.diagonal (fun _ : Fin n => z) = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hDZ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [D]; rfl
    · simp [D, hij]
  let R0 : Matrix (Fin n) (Fin n) ℂ := u * Dinv * star u
  have hMulR : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val) * R0 = 1 := by
    rw [hSub]; dsimp only [R0]
    calc (u * D * star u) * (u * Dinv * star u)
        = u * D * (star u * u) * Dinv * star u := by simp only [Matrix.mul_assoc]
      _ = u * (D * Dinv) * star u := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDD, Matrix.mul_one, hU1]
  have hRMul : R0 * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val) = 1 := by
    rw [hSub]; dsimp only [R0]
    calc (u * Dinv * star u) * (u * D * star u)
        = u * Dinv * (star u * u) * D * star u := by simp only [Matrix.mul_assoc]
      _ = u * (Dinv * D) * star u := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.mul_one, hU1]
  have hDetUnit : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val).det := by
    have h1 := congrArg Matrix.det hMulR
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hInvEq : gueResolvent d s z W = R0 := by
    unfold gueResolvent
    have hL := Matrix.mul_nonsing_inv _ hDetUnit
    calc (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val)⁻¹
        = 1 * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val)⁻¹ := (Matrix.one_mul _).symm
      _ = R0 * ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val) *
          (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val)⁻¹) := by
          rw [← Matrix.mul_assoc, hRMul]
      _ = R0 := by rw [hL, Matrix.mul_one]
  exact ⟨U, by rw [hInvEq]; exact hMulR, by rw [hInvEq]; exact hRMul, hInvEq⟩

theorem trace_gueResolvent_eq {n : ℕ} (d : Fin n → ℝ) (s : ℝ) {z : ℂ} (hz : 0 < z.im)
    (W : HermitianCoordinate n → ℝ) :
    (gueResolvent d s z W).trace =
      ∑ i : Fin n, (z - (finiteIncreasingEigenvalues (gueDeformedHermitian d s W) i : ℂ))⁻¹ := by
  obtain ⟨U, _, _, hEq⟩ := gueResolvent_spectral d s hz W
  have hInv : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Unitary.coe_star]; exact Unitary.coe_star_mul_self U
  rw [hEq, Matrix.trace_mul_cycle, hInv, Matrix.one_mul, Matrix.trace_diagonal]

theorem norm_gueResolvent_entry_le {n : ℕ} (d : Fin n → ℝ) (s : ℝ) {z : ℂ} (hz : 0 < z.im)
    (W : HermitianCoordinate n → ℝ) (a b : Fin n) :
    ‖gueResolvent d s z W a b‖ ≤ 1 / z.im := by
  obtain ⟨U, _, _, hEq⟩ := gueResolvent_spectral d s hz W
  let lam := finiteIncreasingEigenvalues (gueDeformedHermitian d s W)
  have hOp : ‖gueResolvent d s z W‖ ≤ 1 / z.im := by
    rw [hEq]
    change ‖(U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (z - (lam i : ℂ))⁻¹) *
      star (U : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 / z.im
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    rw [cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hApp : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (Matrix.diagonal fun j => (z - (lam j : ℂ))⁻¹) v : EuclideanSpace ℂ (Fin n)) i =
        (z - (lam i : ℂ))⁻¹ * v i := by
      change (WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (Matrix.diagonal fun j => (z - (lam j : ℂ))⁻¹) v)) i = _
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    rw [hApp, norm_mul, mul_pow]
    have hInvLe : ‖(z - (lam i : ℂ))⁻¹‖ ≤ 1 / z.im := by
      rw [norm_inv, one_div]
      refine inv_anti₀ hz ?_
      have hIm : (z - (lam i : ℂ)).im = z.im := by simp
      calc z.im = |(z - (lam i : ℂ)).im| := by rw [hIm, abs_of_pos hz]
        _ ≤ ‖z - (lam i : ℂ)‖ := Complex.abs_im_le_norm _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hInvLe 2) (sq_nonneg _)
  -- Entry bound from `L2Operator` norm via standard basis vectors
  let eb : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single b (1 : ℂ)
  have hEb : ‖eb‖ = 1 := by simp [eb]
  have hApply : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (gueResolvent d s z W) eb :
      EuclideanSpace ℂ (Fin n)) a = gueResolvent d s z W a b := by
    change (WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (gueResolvent d s z W) eb)) a = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec]
    simp [dotProduct, eb, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  have hLe : ‖gueResolvent d s z W a b‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (gueResolvent d s z W) eb‖ := by
    rw [← hApply]; exact PiLp.norm_apply_le _ a
  have hOp' : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (gueResolvent d s z W) eb‖ ≤ 1 / z.im := by
    have h1 := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (gueResolvent d s z W)).le_opNorm eb
    rw [hEb, mul_one] at h1
    exact h1.trans (by rwa [cstar_norm_def] at hOp)
  exact hLe.trans hOp'

theorem hs_sq_gueResolvent_sq_le {n : ℕ} (d : Fin n → ℝ) (s : ℝ) {z : ℂ} (hz : 0 < z.im)
    (W : HermitianCoordinate n → ℝ) :
    let R := gueResolvent d s z W
    (∑ i : Fin n, ∑ j : Fin n, ‖(R * R) i j‖ ^ 2) ≤ (n : ℝ) / z.im ^ 4 := by
  intro R
  obtain ⟨U, _, _, hEq⟩ := gueResolvent_spectral d s hz W
  let lam := finiteIncreasingEigenvalues (gueDeformedHermitian d s W)
  let u : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ)
  have hU1 : u * star u = 1 := by dsimp only [u]; rw [← Unitary.coe_star]; exact Unitary.coe_mul_star_self U
  have hU2 : star u * u = 1 := by dsimp only [u]; rw [← Unitary.coe_star]; exact Unitary.coe_star_mul_self U
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (z - (lam i : ℂ))⁻¹)
  have hR2 : R * R = u * (Dinv * Dinv) * star u := by
    dsimp only [R]; rw [hEq]
    calc (u * Dinv * star u) * (u * Dinv * star u)
        = u * Dinv * (star u * u) * Dinv * star u := by simp only [Matrix.mul_assoc]
      _ = u * (Dinv * Dinv) * star u := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hHS : (∑ i : Fin n, ∑ j : Fin n, ‖(R * R) i j‖ ^ 2) = (((R * R)ᴴ * (R * R)).trace).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hHS, hR2]
  have hConj : (u * (Dinv * Dinv) * star u)ᴴ = u * (Dinv * Dinv)ᴴ * star u := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    change star (star u) * ((Dinv * Dinv)ᴴ * star u) = _
    rw [star_star, Matrix.mul_assoc]
  rw [hConj]
  have hProd : (u * (Dinv * Dinv)ᴴ * star u) * (u * (Dinv * Dinv) * star u) =
      u * ((Dinv * Dinv)ᴴ * (Dinv * Dinv)) * star u := by
    calc (u * (Dinv * Dinv)ᴴ * star u) * (u * (Dinv * Dinv) * star u)
        = u * (Dinv * Dinv)ᴴ * (star u * u) * (Dinv * Dinv) * star u := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hProd, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
  have hDiag : (Dinv * Dinv)ᴴ * (Dinv * Dinv) =
      Matrix.diagonal (fun i => ((‖(z - (lam i : ℂ))⁻¹‖ ^ 4 : ℝ) : ℂ)) := by
    dsimp only [Dinv]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, map_mul]
      rw [show conj (z - (lam i : ℂ))⁻¹ * conj (z - (lam i : ℂ))⁻¹ * ((z - (lam i : ℂ))⁻¹ * (z - (lam i : ℂ))⁻¹) =
          ((z - (lam i : ℂ))⁻¹ * conj (z - (lam i : ℂ))⁻¹) ^ 2 by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    · simp [hij]
  rw [hDiag, Matrix.trace_diagonal, Complex.re_sum]
  calc (∑ i : Fin n, (((‖(z - (lam i : ℂ))⁻¹‖ ^ 4 : ℝ) : ℂ)).re)
      = ∑ i : Fin n, ‖(z - (lam i : ℂ))⁻¹‖ ^ 4 := by
        apply Finset.sum_congr rfl; intro i _; exact Complex.ofReal_re _
    _ ≤ ∑ _ : Fin n, (1 / z.im) ^ 4 := by
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 4
        rw [norm_inv, one_div]
        refine inv_anti₀ hz ?_
        have hIm : (z - (lam i : ℂ)).im = z.im := by simp
        calc z.im = |(z - (lam i : ℂ)).im| := by rw [hIm, abs_of_pos hz]
          _ ≤ ‖z - (lam i : ℂ)‖ := Complex.abs_im_le_norm _
    _ = (n : ℝ) / z.im ^ 4 := by simp [one_div, inv_pow, div_eq_mul_inv]

/-- Entrywise `HasFDerivAt` and `C²` global bounds for `W ↦ gueResolvent d s z W a b`. -/
theorem hasFDerivAt_gueResolvent_entry {n : ℕ} (d : Fin n → ℝ) (s : ℝ) {z : ℂ} (hz : 0 < z.im)
    (W : HermitianCoordinate n → ℝ) (a b : Fin n) :
    HasFDerivAt (fun V : HermitianCoordinate n → ℝ => gueResolvent d s z V a b)
      (LinearMap.toContinuousLinearMap
        { toFun := fun h => ((s : ℂ) • (gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W)) a b
          map_add' := fun h₁ h₂ => by
            rw [hermitianOfCoordinates_add, Matrix.mul_add, Matrix.add_mul, smul_add]; rfl
          map_smul' := fun c h => by
            rw [hermitianOfCoordinates_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm (s : ℂ) c]
            simp [Matrix.smul_apply, Complex.real_smul] }) W := by
  let L : (HermitianCoordinate n → ℝ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun h => ((s : ℂ) • (gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W)) a b
      map_add' := fun h₁ h₂ => by
        rw [hermitianOfCoordinates_add, Matrix.mul_add, Matrix.add_mul, smul_add]; rfl
      map_smul' := fun c h => by
        rw [hermitianOfCoordinates_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm (s : ℂ) c]
        simp [Matrix.smul_apply, Complex.real_smul] }
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hId (h : HermitianCoordinate n → ℝ) :
      gueResolvent d s z (W + h) - gueResolvent d s z W =
        (s : ℂ) • (gueResolvent d s z (W + h) * (hermitianOfCoordinates h).val * gueResolvent d s z W) := by
    obtain ⟨_, _, hL1, _⟩ := gueResolvent_spectral d s hz (W + h)
    obtain ⟨_, hR2, _, _⟩ := gueResolvent_spectral d s hz W
    have hDiff : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val) -
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s (W + h)).val) =
        (s : ℂ) • (hermitianOfCoordinates h).val := by
      rw [gueDeformedHermitian_val, gueDeformedHermitian_val, hermitianOfCoordinates_add, smul_add]
      abel
    calc gueResolvent d s z (W + h) - gueResolvent d s z W
        = gueResolvent d s z (W + h) *
            ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val) * gueResolvent d s z W) -
          (gueResolvent d s z (W + h) *
            (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s (W + h)).val)) *
            gueResolvent d s z W := by rw [hR2, hL1, Matrix.mul_one, Matrix.one_mul]
      _ = gueResolvent d s z (W + h) *
            ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s W).val) -
             (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (gueDeformedHermitian d s (W + h)).val)) *
            gueResolvent d s z W := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (s : ℂ) • (gueResolvent d s z (W + h) * (hermitianOfCoordinates h).val * gueResolvent d s z W) := by
          rw [hDiff, Matrix.mul_smul, Matrix.smul_mul]
  have hDiff2 (h : HermitianCoordinate n → ℝ) :
      gueResolvent d s z (W + h) - gueResolvent d s z W -
        (s : ℂ) • (gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W) =
        (s : ℂ) ^ 2 • (gueResolvent d s z (W + h) * (hermitianOfCoordinates h).val *
          gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W) := by
    rw [hId h]
    calc (s : ℂ) • (gueResolvent d s z (W + h) * (hermitianOfCoordinates h).val * gueResolvent d s z W) -
          (s : ℂ) • (gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W)
        = (s : ℂ) • ((gueResolvent d s z (W + h) - gueResolvent d s z W) *
            (hermitianOfCoordinates h).val * gueResolvent d s z W) := by
          rw [← smul_sub, ← Matrix.sub_mul, ← Matrix.sub_mul]
      _ = (s : ℂ) ^ 2 • (gueResolvent d s z (W + h) * (hermitianOfCoordinates h).val *
            gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W) := by
          rw [hId h, Matrix.smul_mul, Matrix.smul_mul, smul_smul, sq]
  have hHEntry (h : HermitianCoordinate n → ℝ) (i j : Fin n) :
      ‖(hermitianOfCoordinates h).val i j‖ ≤ 2 * ‖h‖ := by
    unfold hermitianOfCoordinates upperHemCoords
    dsimp only
    have hSq : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [dif_pos hij, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      refine (div_le_self (norm_nonneg _) hSq).trans ?_
      let c1 : HermitianCoordinate n := .inr (⟨(i, j), hij⟩, false)
      let c2 : HermitianCoordinate n := .inr (⟨(i, j), hij⟩, true)
      calc ‖(h c1 : ℂ) + Complex.I * (h c2 : ℂ)‖
          ≤ ‖(h c1 : ℂ)‖ + ‖Complex.I * (h c2 : ℂ)‖ := norm_add_le _ _
        _ = |h c1| + |h c2| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖h‖ + ‖h‖ := add_le_add (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h c1)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h c2)
        _ = 2 * ‖h‖ := by ring
    · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _), Complex.norm_real]
      calc ‖h (.inl i)‖ ≤ ‖h‖ := norm_le_pi_norm h _
        _ ≤ 2 * ‖h‖ := by linarith [norm_nonneg h]
    · rw [dif_neg (not_lt_of_gt hji), dif_pos hji, Complex.norm_conj, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      refine (div_le_self (norm_nonneg _) hSq).trans ?_
      let c1 : HermitianCoordinate n := .inr (⟨(j, i), hji⟩, false)
      let c2 : HermitianCoordinate n := .inr (⟨(j, i), hji⟩, true)
      calc ‖(h c1 : ℂ) + Complex.I * (h c2 : ℂ)‖
          ≤ ‖(h c1 : ℂ)‖ + ‖Complex.I * (h c2 : ℂ)‖ := norm_add_le _ _
        _ = |h c1| + |h c2| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖h‖ + ‖h‖ := add_le_add (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h c1)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h c2)
        _ = 2 * ‖h‖ := by ring
  let C_rem : ℝ := s ^ 2 * (n : ℝ) ^ 4 * (1 / z.im) ^ 3 * 4
  have hBound (h : HermitianCoordinate n → ℝ) :
      ‖gueResolvent d s z (W + h) a b - gueResolvent d s z W a b - L h‖ ≤ C_rem * ‖h‖ ^ 2 := by
    have hE := congrFun (congrFun (hDiff2 h) a) b
    change ‖(gueResolvent d s z (W + h) - gueResolvent d s z W -
      (s : ℂ) • (gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W)) a b‖ ≤ _
    rw [hE, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hM5 : ∀ (A B C D E : Matrix (Fin n) (Fin n) ℂ) (BA BB BC BD BE : ℝ),
        0 ≤ BA → 0 ≤ BB → 0 ≤ BC → 0 ≤ BD → 0 ≤ BE →
        (∀ i j, ‖A i j‖ ≤ BA) → (∀ i j, ‖B i j‖ ≤ BB) → (∀ i j, ‖C i j‖ ≤ BC) →
        (∀ i j, ‖D i j‖ ≤ BD) → (∀ i j, ‖E i j‖ ≤ BE) →
        ‖(A * B * C * D * E) a b‖ ≤ (n : ℝ) ^ 4 * (BA * BB * BC * BD * BE) := by
      intro A B C D E BA BB BC BD BE hBA hBB hBC hBD hBE hA hB hC hD hE
      have hMul2 : ∀ (X Y : Matrix (Fin n) (Fin n) ℂ) (BX BY : ℝ),
          0 ≤ BX → 0 ≤ BY → (∀ i j, ‖X i j‖ ≤ BX) → (∀ i j, ‖Y i j‖ ≤ BY) →
          ∀ i j, ‖(X * Y) i j‖ ≤ (n : ℝ) * (BX * BY) := fun X Y BX BY hBX hBY hX hY i j => by
        rw [Matrix.mul_apply]
        calc ‖∑ k : Fin n, X i k * Y k j‖
            ≤ ∑ k : Fin n, ‖X i k * Y k j‖ := norm_sum_le _ _
          _ ≤ ∑ _ : Fin n, BX * BY := Finset.sum_le_sum fun k _ => by
              rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) hBX
          _ = (n : ℝ) * (BX * BY) := by simp
      have h1 := hMul2 A B BA BB hBA hBB hA hB
      have h2 := hMul2 (A * B) C ((n : ℝ) * (BA * BB)) BC (by positivity) hBC h1 hC
      have h3 := hMul2 (A * B * C) D ((n : ℝ) * ((n : ℝ) * (BA * BB) * BC)) BD (by positivity) hBD h2 hD
      have h4 := hMul2 (A * B * C * D) E ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (BA * BB) * BC) * BD)) BE
        (by positivity) hBE h3 hE a b
      refine h4.trans_eq (by ring)
    have h5 := hM5 (gueResolvent d s z (W + h)) (hermitianOfCoordinates h).val
      (gueResolvent d s z W) (hermitianOfCoordinates h).val (gueResolvent d s z W)
      (1 / z.im) (2 * ‖h‖) (1 / z.im) (2 * ‖h‖) (1 / z.im)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (norm_gueResolvent_entry_le d s hz (W + h)) (hHEntry h)
      (norm_gueResolvent_entry_le d s hz W) (hHEntry h)
      (norm_gueResolvent_entry_le d s hz W)
    calc s ^ 2 * ‖(gueResolvent d s z (W + h) * (hermitianOfCoordinates h).val *
            gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W) a b‖
        ≤ s ^ 2 * ((n : ℝ) ^ 4 * (1 / z.im * (2 * ‖h‖) * (1 / z.im) * (2 * ‖h‖) * (1 / z.im))) :=
          mul_le_mul_of_nonneg_left h5 (sq_nonneg s)
      _ = C_rem * ‖h‖ ^ 2 := by dsimp only [C_rem]; ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : HermitianCoordinate n → ℝ)
    (show 0 < ε / (C_rem + 1) by positivity)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  refine (hBound h).trans ?_
  have h1 : C_rem * ‖h‖ ≤ ε := by
    have hCr : 0 ≤ C_rem := by dsimp only [C_rem]; positivity
    have hLt : C_rem * ‖h‖ ≤ (C_rem + 1) * (ε / (C_rem + 1)) :=
      mul_le_mul (by linarith) hh.le (norm_nonneg h) (by linarith)
    rwa [mul_div_cancel₀ _ (by linarith : C_rem + 1 ≠ 0)] at hLt
  calc C_rem * ‖h‖ ^ 2 = (C_rem * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)

set_option maxHeartbeats 1000000 in
/-- Global `C²` smoothness and derivative bounds for `W ↦ gueResolvent d s z W a b`. -/
theorem contDiff_gueResolvent_entry {n : ℕ} (d : Fin n → ℝ) (s : ℝ) {z : ℂ} (hz : 0 < z.im)
    (a b : Fin n) :
    ContDiff ℝ 2 (fun W : HermitianCoordinate n → ℝ => gueResolvent d s z W a b) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ W, ‖gueResolvent d s z W a b‖ ≤ C) ∧
      (∀ W, ‖fderiv ℝ (fun V => gueResolvent d s z V a b) W‖ ≤ C) := by
  have hDiff1 : ∀ i j W, DifferentiableAt ℝ (fun V => gueResolvent d s z V i j) W :=
    fun i j W => (hasFDerivAt_gueResolvent_entry d s hz W i j).differentiableAt
  have hCont0 (i j : Fin n) : Continuous (fun V => gueResolvent d s z V i j) :=
    continuous_iff_continuousAt.mpr fun W => (hDiff1 i j W).continuousAt
  have hFDerivEq (i j : Fin n) (W : HermitianCoordinate n → ℝ) (h : HermitianCoordinate n → ℝ) :
      fderiv ℝ (fun V => gueResolvent d s z V i j) W h =
        ∑ p : Fin n, ∑ q : Fin n,
          (s : ℂ) * gueResolvent d s z W i p * (hermitianOfCoordinates h).val p q * gueResolvent d s z W q j := by
    rw [(hasFDerivAt_gueResolvent_entry d s hz W i j).fderiv]
    change ((s : ℂ) • (gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W)) i j = _
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _; ring
  -- Express `fderiv` as a finite sum of products of entries times constant CLMs
  let eCLM (p q : Fin n) : (HermitianCoordinate n → ℝ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun h => (hermitianOfCoordinates h).val p q
        map_add' := fun h₁ h₂ => by rw [hermitianOfCoordinates_add]; rfl
        map_smul' := fun c h => by rw [hermitianOfCoordinates_smul]; simp [Matrix.smul_apply, Complex.real_smul] }
  have hFDerivCLM (i j : Fin n) :
      fderiv ℝ (fun V => gueResolvent d s z V i j) = fun W =>
        ∑ p : Fin n, ∑ q : Fin n,
          ((s : ℂ) * gueResolvent d s z W i p * gueResolvent d s z W q j) • eCLM p q := by
    funext W; ext h
    rw [hFDerivEq, ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl; intro p _
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl; intro q _
    simp only [ContinuousLinearMap.smul_apply, eCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]; ring
  have hCD1 (i j : Fin n) : ContDiff ℝ 1 (fun V => gueResolvent d s z V i j) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun W => hDiff1 i j W, ?_⟩
    rw [hFDerivCLM i j]
    refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
    exact ((continuous_const.mul (hCont0 i p)).mul (hCont0 q j)).smul continuous_const
  have hCD2 : ContDiff ℝ 2 (fun V => gueResolvent d s z V a b) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun W => hDiff1 a b W, by simp, ?_⟩
    rw [hFDerivCLM a b]
    refine ContDiff.sum (s := Finset.univ) fun p _ => ContDiff.sum (s := Finset.univ) fun q _ => ?_
    have hTerm : ContDiff ℝ 1 (fun W => (s : ℂ) * gueResolvent d s z W a p * gueResolvent d s z W q b) :=
      (contDiff_const.mul (hCD1 a p)).mul (hCD1 q b)
    let smulMap : ℂ →L[ℝ] ((HermitianCoordinate n → ℝ) →L[ℝ] ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun c : ℂ => c • eCLM p q
          map_add' := fun c₁ c₂ => add_smul c₁ c₂ (eCLM p q)
          map_smul' := fun r c => by
            ext h; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
              Complex.real_smul]; ring }
    exact smulMap.contDiff.comp hTerm
  let B_e : ℝ := ∑ p : Fin n, ∑ q : Fin n, ‖eCLM p q‖
  let C : ℝ := max (1 / z.im) (|s| * (1 / z.im) ^ 2 * B_e)
  refine ⟨hCD2, C, le_trans (by positivity) (le_max_left _ _),
    fun W => (norm_gueResolvent_entry_le d s hz W a b).trans (le_max_left _ _),
    fun W => (?_ : ‖fderiv ℝ (fun V => gueResolvent d s z V a b) W‖ ≤ |s| * (1 / z.im) ^ 2 * B_e).trans (le_max_right _ _)⟩
  rw [hFDerivCLM a b]
  calc ‖∑ p : Fin n, ∑ q : Fin n, ((s : ℂ) * gueResolvent d s z W a p * gueResolvent d s z W q b) • eCLM p q‖
      ≤ ∑ p : Fin n, ∑ q : Fin n, ‖((s : ℂ) * gueResolvent d s z W a p * gueResolvent d s z W q b) • eCLM p q‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ p : Fin n, ∑ q : Fin n, (|s| * (1 / z.im) ^ 2) * ‖eCLM p q‖ := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [sq]
        have h1 := norm_gueResolvent_entry_le d s hz W a p
        have h2 := norm_gueResolvent_entry_le d s hz W q b
        have h12 : ‖gueResolvent d s z W a p‖ * ‖gueResolvent d s z W q b‖ ≤ (1 / z.im) * (1 / z.im) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        calc |s| * ‖gueResolvent d s z W a p‖ * ‖gueResolvent d s z W q b‖
            = |s| * (‖gueResolvent d s z W a p‖ * ‖gueResolvent d s z W q b‖) := by ring
          _ ≤ |s| * ((1 / z.im) * (1 / z.im)) := mul_le_mul_of_nonneg_left h12 (abs_nonneg s)
    _ = |s| * (1 / z.im) ^ 2 * B_e := by
        dsimp only [B_e]; simp_rw [← Finset.mul_sum]

set_option maxHeartbeats 1200000 in
/-- **GUE Resolvent Variance Bound & Pastur Self-Consistent Equation (`gue_resolvent_pastur_bound`)**:
for `H(W) = diag(d) + √(Δ / k) • H(W)` (`W ~ standardGaussianVectorMeasure (HermitianCoordinate n)`)
and `m_H(z, W) = (1 / k) * Tr(gueResolvent d √(Δ/k) z W)` (`z.im > 0`):
1. `∫ ‖m_H(z, W) - E[m_H(z)]‖² dγ ≤ (Δ * M) / (k² * z.im⁴)` (from `gaussian_poincare_le` + Parseval).
2. `‖E[m_H(z)] - (1 / k) * ∑ a, (z - d a - Δ * E[m_H(z)])⁻¹‖ ≤ Δ * M * √(Δ * M) / (k * z.im⁴)`
   (from `gaussian_ibp_vec` + `sum_gueBasisMat_mul_mul`). -/
theorem gue_resolvent_pastur_bound {n k : ℕ} (hk : 0 < k) {dt : ℝ} (hdt : 0 < dt)
    (d : Fin n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    let γ := standardGaussianVectorMeasure (HermitianCoordinate n)
    let s := Real.sqrt (dt / (k : ℝ))
    let M : ℝ := (n : ℝ) / (k : ℝ)
    let mH (W : HermitianCoordinate n → ℝ) : ℂ := ((1 / (k : ℝ)) : ℂ) * (gueResolvent d s z W).trace
    let mBar : ℂ := ∫ W, mH W ∂γ
    mBar.im ≤ 0 ∧
    (∫ W, ‖mH W - mBar‖ ^ 2 ∂γ) ≤ dt * M / ((k : ℝ) ^ 2 * z.im ^ 4) ∧
    ‖mBar - ((1 / (k : ℝ)) : ℂ) * ∑ a : Fin n, (z - (d a : ℂ) - (dt : ℂ) * mBar)⁻¹‖ ≤
      dt * M * Real.sqrt (dt * M) / ((k : ℝ) * z.im ^ 4) := by
  intro γ s M mH mBar
  haveI : IsProbabilityMeasure γ := inferInstance
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsSq : s ^ 2 = dt / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hsK : (s : ℂ) ^ 2 * (k : ℂ) = (dt : ℂ) := by
    rw [← Complex.ofReal_pow, hsSq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1; exact div_mul_cancel₀ dt hkR.ne'
  -- Smoothness and bounds on `mH`
  have hEntryCD (a b : Fin n) := contDiff_gueResolvent_entry d s hz a b
  have hIntEntry (a b : Fin n) : Integrable (fun W => gueResolvent d s z W a b) γ :=
    (integrable_const (1 / z.im)).mono' (hEntryCD a b).1.continuous.aestronglyMeasurable
      (ae_of_all _ fun W => norm_gueResolvent_entry_le d s hz W a b)
  have hmH_im_nonpos (W : HermitianCoordinate n → ℝ) : (mH W).im ≤ 0 := by
    dsimp only [mH]
    rw [trace_gueResolvent_eq d s hz W]
    have hCast : ((1 / (k : ℝ) : ℂ)) = (((1 / (k : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
    have hIm : (((1 / (k : ℝ)) : ℂ) * ∑ i : Fin n,
        (z - (finiteIncreasingEigenvalues (gueDeformedHermitian d s W) i : ℂ))⁻¹).im =
        (1 / (k : ℝ)) * ∑ i : Fin n,
          ((z - (finiteIncreasingEigenvalues (gueDeformedHermitian d s W) i : ℂ))⁻¹).im := by
      rw [hCast, Complex.im_ofReal_mul, Complex.im_sum]
    rw [hIm]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ => ?_)
    rw [Complex.inv_im]
    have hZim : (z - (finiteIncreasingEigenvalues (gueDeformedHermitian d s W) i : ℂ)).im = z.im := by simp
    rw [hZim]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hIntMH : Integrable mH γ := by
    have hEq : mH = fun W => ((1 / (k : ℝ)) : ℂ) * ∑ a : Fin n, gueResolvent d s z W a a := by
      funext W; rfl
    rw [hEq]
    exact (integrable_finsetSum Finset.univ fun a _ => hIntEntry a a).const_mul _
  have hmBarIm : mBar.im ≤ 0 := by
    dsimp only [mBar]
    have h1 : (∫ W, mH W ∂γ).im = ∫ W, (mH W).im ∂γ :=
      (Complex.imCLM.integral_comp_comm hIntMH).symm
    rw [h1]
    exact integral_nonpos hmH_im_nonpos
  -- Part A: Variance bound via `gaussian_poincare_le` on `Re mH` and `Im mH`
  have hCD_mH : ContDiff ℝ 2 mH := by
    have hEq : mH = fun W => ((1 / (k : ℝ)) : ℂ) * ∑ a : Fin n, gueResolvent d s z W a a := rfl
    rw [hEq]
    exact contDiff_const.mul (ContDiff.sum fun a _ => (hEntryCD a a).1)
  have hCastK : ((1 / (k : ℝ)) : ℂ) = (((1 / (k : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
  have hFDeriv_mH (W : HermitianCoordinate n → ℝ) (h : HermitianCoordinate n → ℝ) :
      fderiv ℝ mH W h = ((1 / (k : ℝ)) : ℂ) * ((s : ℂ) * (gueResolvent d s z W * gueResolvent d s z W *
        (hermitianOfCoordinates h).val).trace) := by
    have hSum : HasFDerivAt (fun V => ∑ a : Fin n, gueResolvent d s z V a a)
        (∑ a : Fin n, fderiv ℝ (fun V => gueResolvent d s z V a a) W) W :=
      HasFDerivAt.fun_sum fun a _ => ((hEntryCD a a).1.differentiable (by norm_num) W).hasFDerivAt
    have hMul := hSum.const_mul (((1 / (k : ℝ)) : ℂ))
    have hEq : mH = fun V => ((1 / (k : ℝ)) : ℂ) * ∑ a : Fin n, gueResolvent d s z V a a := rfl
    rw [hEq, hMul.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
    congr 1
    have hEach (a : Fin n) : fderiv ℝ (fun V => gueResolvent d s z V a a) W h =
        (s : ℂ) * (gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W) a a := by
      rw [(hasFDerivAt_gueResolvent_entry d s hz W a a).fderiv]
      rfl
    simp_rw [hEach, ← Finset.mul_sum]
    congr 1
    change (gueResolvent d s z W * (hermitianOfCoordinates h).val * gueResolvent d s z W).trace = _
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have hBnd_mH : ∃ C : ℝ, 0 ≤ C ∧ (∀ W, ‖mH W‖ ≤ C) ∧ (∀ W, ‖fderiv ℝ mH W‖ ≤ C) := by
    have hAll (a : Fin n) := (hEntryCD a a).2
    choose C_a hCa0 hCaB0 hCaB1 using hAll
    let C := (1 / (k : ℝ)) * ∑ a : Fin n, C_a a
    refine ⟨C, mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => hCa0 a), fun W => ?_, fun W => ?_⟩
    · change ‖((1 / (k : ℝ)) : ℂ) * ∑ a : Fin n, gueResolvent d s z W a a‖ ≤ C
      rw [hCastK, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hCaB0 a W)) (by positivity)
    · have hSum : HasFDerivAt (fun V => ∑ a : Fin n, gueResolvent d s z V a a)
          (∑ a : Fin n, fderiv ℝ (fun V => gueResolvent d s z V a a) W) W :=
        HasFDerivAt.fun_sum fun a _ => ((hEntryCD a a).1.differentiable (by norm_num) W).hasFDerivAt
      have hMul := hSum.const_mul (((1 / (k : ℝ)) : ℂ))
      have hEq : mH = fun V => ((1 / (k : ℝ)) : ℂ) * ∑ a : Fin n, gueResolvent d s z V a a := rfl
      rw [hEq, hMul.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => hCa0 a)) fun h => ?_
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, hCastK,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hkR)]
      calc (1 / (k : ℝ)) * ‖∑ a : Fin n, fderiv ℝ (fun V => gueResolvent d s z V a a) W h‖
          ≤ (1 / (k : ℝ)) * ∑ a : Fin n, ‖fderiv ℝ (fun V => gueResolvent d s z V a a) W h‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (1 / (k : ℝ)) * ∑ a : Fin n, C_a a * ‖h‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
              (ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right (hCaB1 a W) (norm_nonneg h)))
              (by positivity)
        _ = C * ‖h‖ := by dsimp only [C]; rw [← Finset.sum_mul]; ring
  obtain ⟨Cm, hCm0, hCmB0, hCmB1⟩ := hBnd_mH
  have hReOp : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm w
  have hImOp : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm w
  have hPoincRe := gaussian_poincare_le (f := fun W => (mH W).re) hCm0 (Complex.reCLM.contDiff.comp hCD_mH)
    (fun W => (Complex.abs_re_le_norm _).trans (hCmB0 W))
    (fun W => by
      have h1 := (Complex.reCLM.hasFDerivAt.comp W ((hCD_mH.differentiable (by norm_num) W).hasFDerivAt)).fderiv
      change ‖fderiv ℝ (Complex.reCLM ∘ mH) W‖ ≤ Cm
      rw [h1]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hReOp (hCmB1 W) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])))
  have hPoincIm := gaussian_poincare_le (f := fun W => (mH W).im) hCm0 (Complex.imCLM.contDiff.comp hCD_mH)
    (fun W => (Complex.abs_im_le_norm _).trans (hCmB0 W))
    (fun W => by
      have h1 := (Complex.imCLM.hasFDerivAt.comp W ((hCD_mH.differentiable (by norm_num) W).hasFDerivAt)).fderiv
      change ‖fderiv ℝ (Complex.imCLM ∘ mH) W‖ ≤ Cm
      rw [h1]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hImOp (hCmB1 W) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])))
  have hVarBound : (∫ W, ‖mH W - mBar‖ ^ 2 ∂γ) ≤ dt * M / ((k : ℝ) ^ 2 * z.im ^ 4) := by
    dsimp only at hPoincRe hPoincIm
    have hReInt : (∫ W, (mH W).re ∂γ) = mBar.re := (Complex.reCLM.integral_comp_comm hIntMH)
    have hImInt : (∫ W, (mH W).im ∂γ) = mBar.im := (Complex.imCLM.integral_comp_comm hIntMH)
    rw [hReInt] at hPoincRe
    rw [hImInt] at hPoincIm
    have hIntReVar : Integrable (fun W => ((mH W).re - mBar.re) ^ 2) γ :=
      (integrable_const ((Cm + |mBar.re|) ^ 2)).mono'
        ((Complex.continuous_re.comp hCD_mH.continuous).sub continuous_const |>.pow 2).aestronglyMeasurable
        (ae_of_all _ fun W => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
            ((Complex.abs_re_le_norm _).trans (hCmB0 W)) le_rfl)) 2)
    have hIntImVar : Integrable (fun W => ((mH W).im - mBar.im) ^ 2) γ :=
      (integrable_const ((Cm + |mBar.im|) ^ 2)).mono'
        ((Complex.continuous_im.comp hCD_mH.continuous).sub continuous_const |>.pow 2).aestronglyMeasurable
        (ae_of_all _ fun W => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
            ((Complex.abs_im_le_norm _).trans (hCmB0 W)) le_rfl)) 2)
    have hNormSplit (W : HermitianCoordinate n → ℝ) :
        ‖mH W - mBar‖ ^ 2 = ((mH W).re - mBar.re) ^ 2 + ((mH W).im - mBar.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    have hGradPt (W : HermitianCoordinate n → ℝ) :
        (∑ c : HermitianCoordinate n, (fderiv ℝ (fun V => (mH V).re) W (Pi.single c (1 : ℝ))) ^ 2) +
        (∑ c : HermitianCoordinate n, (fderiv ℝ (fun V => (mH V).im) W (Pi.single c (1 : ℝ))) ^ 2) ≤
        dt * M / ((k : ℝ) ^ 2 * z.im ^ 4) := by
      rw [← Finset.sum_add_distrib]
      have hEach (c : HermitianCoordinate n) :
          (fderiv ℝ (fun V => (mH V).re) W (Pi.single c (1 : ℝ))) ^ 2 +
          (fderiv ℝ (fun V => (mH V).im) W (Pi.single c (1 : ℝ))) ^ 2 =
          (s ^ 2 / (k : ℝ) ^ 2) * ‖(gueResolvent d s z W * gueResolvent d s z W * gueBasisMat c).trace‖ ^ 2 := by
        have hR1 : fderiv ℝ (fun V => (mH V).re) W (Pi.single c (1 : ℝ)) = (fderiv ℝ mH W (Pi.single c (1 : ℝ))).re := by
          have h1 := (Complex.reCLM.hasFDerivAt.comp W ((hCD_mH.differentiable (by norm_num) W).hasFDerivAt)).fderiv
          change fderiv ℝ (Complex.reCLM ∘ mH) W _ = _
          rw [h1]; rfl
        have hI1 : fderiv ℝ (fun V => (mH V).im) W (Pi.single c (1 : ℝ)) = (fderiv ℝ mH W (Pi.single c (1 : ℝ))).im := by
          have h1 := (Complex.imCLM.hasFDerivAt.comp W ((hCD_mH.differentiable (by norm_num) W).hasFDerivAt)).fderiv
          change fderiv ℝ (Complex.imCLM ∘ mH) W _ = _
          rw [h1]; rfl
        rw [hR1, hI1, show (fderiv ℝ mH W _).re ^ 2 + (fderiv ℝ mH W _).im ^ 2 = ‖fderiv ℝ mH W _‖ ^ 2 by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
        rw [hFDeriv_mH, hCastK, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        change (1 / (k : ℝ)) ^ 2 * (s ^ 2 * ‖(gueResolvent d s z W * gueResolvent d s z W * gueBasisMat c).trace‖ ^ 2) = _
        ring
      simp_rw [hEach, ← Finset.mul_sum, sum_norm_sq_trace_mul_gueBasisMat]
      calc (s ^ 2 / (k : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ‖(gueResolvent d s z W * gueResolvent d s z W) i j‖ ^ 2
          ≤ (s ^ 2 / (k : ℝ) ^ 2) * ((n : ℝ) / z.im ^ 4) :=
            mul_le_mul_of_nonneg_left (hs_sq_gueResolvent_sq_le d s hz W) (by positivity)
        _ = dt * M / ((k : ℝ) ^ 2 * z.im ^ 4) := by
            rw [hsSq]; dsimp only [M]; field_simp [hkR.ne', hz.ne']
    have hIntGRe : Integrable (fun W => ∑ c : HermitianCoordinate n,
        (fderiv ℝ (fun V => (mH V).re) W (Pi.single c (1 : ℝ))) ^ 2) γ :=
      integrable_finsetSum Finset.univ fun c _ => by
        refine (integrable_const (Cm ^ 2)).mono' ?_ (ae_of_all _ fun W => ?_)
        · have hCDre : ContDiff ℝ 1 (fderiv ℝ (fun V => (mH V).re)) :=
            ContDiff.fderiv_right (m := 1) (Complex.reCLM.contDiff.comp hCD_mH) (by norm_num)
          exact ((hCDre.continuous.clm_apply continuous_const).pow 2).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 := (Complex.reCLM.hasFDerivAt.comp W ((hCD_mH.differentiable (by norm_num) W).hasFDerivAt)).fderiv
          have hP1 : ‖(Pi.single c (1 : ℝ) : HermitianCoordinate n → ℝ)‖ ≤ 1 := by
            rw [Pi.norm_def]
            exact_mod_cast (Finset.sup_le fun j _ => by rw [Pi.single_apply]; split_ifs <;> simp :
              (Finset.univ.sup fun j : HermitianCoordinate n => ‖(Pi.single c (1 : ℝ) : HermitianCoordinate n → ℝ) j‖₊) ≤ 1)
          have hB : |fderiv ℝ (fun V => (mH V).re) W (Pi.single c (1 : ℝ))| ≤ Cm := by
            change ‖fderiv ℝ (Complex.reCLM ∘ mH) W _‖ ≤ Cm
            rw [h1]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              ((mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                ((mul_le_mul hReOp (hCmB1 W) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))) (norm_nonneg _)).trans
                ((mul_le_mul_of_nonneg_left hP1 hCm0).trans (by rw [mul_one])))
          exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    have hIntGIm : Integrable (fun W => ∑ c : HermitianCoordinate n,
        (fderiv ℝ (fun V => (mH V).im) W (Pi.single c (1 : ℝ))) ^ 2) γ :=
      integrable_finsetSum Finset.univ fun c _ => by
        refine (integrable_const (Cm ^ 2)).mono' ?_ (ae_of_all _ fun W => ?_)
        · have hCDim : ContDiff ℝ 1 (fderiv ℝ (fun V => (mH V).im)) :=
            ContDiff.fderiv_right (m := 1) (Complex.imCLM.contDiff.comp hCD_mH) (by norm_num)
          exact ((hCDim.continuous.clm_apply continuous_const).pow 2).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 := (Complex.imCLM.hasFDerivAt.comp W ((hCD_mH.differentiable (by norm_num) W).hasFDerivAt)).fderiv
          have hP1 : ‖(Pi.single c (1 : ℝ) : HermitianCoordinate n → ℝ)‖ ≤ 1 := by
            rw [Pi.norm_def]
            exact_mod_cast (Finset.sup_le fun j _ => by rw [Pi.single_apply]; split_ifs <;> simp :
              (Finset.univ.sup fun j : HermitianCoordinate n => ‖(Pi.single c (1 : ℝ) : HermitianCoordinate n → ℝ) j‖₊) ≤ 1)
          have hB : |fderiv ℝ (fun V => (mH V).im) W (Pi.single c (1 : ℝ))| ≤ Cm := by
            change ‖fderiv ℝ (Complex.imCLM ∘ mH) W _‖ ≤ Cm
            rw [h1]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              ((mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                ((mul_le_mul hImOp (hCmB1 W) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))) (norm_nonneg _)).trans
                ((mul_le_mul_of_nonneg_left hP1 hCm0).trans (by rw [mul_one])))
          exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    calc (∫ W, ‖mH W - mBar‖ ^ 2 ∂γ)
        = (∫ W, ((mH W).re - mBar.re) ^ 2 ∂γ) + (∫ W, ((mH W).im - mBar.im) ^ 2 ∂γ) := by
          simp_rw [hNormSplit]; exact integral_add hIntReVar hIntImVar
      _ ≤ (∫ W, ∑ c, (fderiv ℝ (fun V => (mH V).re) W (Pi.single c (1 : ℝ))) ^ 2 ∂γ) +
          (∫ W, ∑ c, (fderiv ℝ (fun V => (mH V).im) W (Pi.single c (1 : ℝ))) ^ 2 ∂γ) :=
          add_le_add hPoincRe hPoincIm
      _ = ∫ W, ((∑ c, (fderiv ℝ (fun V => (mH V).re) W (Pi.single c (1 : ℝ))) ^ 2) +
            (∑ c, (fderiv ℝ (fun V => (mH V).im) W (Pi.single c (1 : ℝ))) ^ 2)) ∂γ :=
          (integral_add hIntGRe hIntGIm).symm
      _ ≤ ∫ _, (dt * M / ((k : ℝ) ^ 2 * z.im ^ 4)) ∂γ :=
          integral_mono (hIntGRe.add hIntGIm) (integrable_const _) hGradPt
      _ = dt * M / ((k : ℝ) ^ 2 * z.im ^ 4) := by simp
  -- Part B: Pastur self-consistent equation via `gaussian_ibp_vec`
  have hPastur : ‖mBar - ((1 / (k : ℝ)) : ℂ) * ∑ a : Fin n, (z - (d a : ℂ) - (dt : ℂ) * mBar)⁻¹‖ ≤
      dt * M * Real.sqrt (dt * M) / ((k : ℝ) * z.im ^ 4) := by
    -- Complex vector IBP for any `C¹` globally bounded `F : (HermitianCoordinate n → ℝ) → ℂ`
    have hCIBP : ∀ (F : (HermitianCoordinate n → ℝ) → ℂ) (CF : ℝ), 0 ≤ CF → ContDiff ℝ 1 F →
        (∀ W, ‖F W‖ ≤ CF) → (∀ W, ‖fderiv ℝ F W‖ ≤ CF) →
        ∀ c : HermitianCoordinate n,
          (∫ W, F W * (W c : ℂ) ∂γ) = ∫ W, fderiv ℝ F W (Pi.single c (1 : ℝ)) ∂γ := by
      intro F CF hCF hFCD hFB0 hFB1 c
      have hEachAbs : Integrable (fun W : HermitianCoordinate n → ℝ => |W c|) γ := by
        have hEv := measurePreserving_eval (fun _ : HermitianCoordinate n => gaussianReal 0 1) c
        have h1 : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) := by
          simpa only [Real.norm_eq_abs, id_eq] using ((memLp_id_gaussianReal 2).integrable one_le_two).norm
        refine ⟨(continuous_abs.comp (continuous_apply c)).aestronglyMeasurable, ?_⟩
        change (∫⁻ z : HermitianCoordinate n → ℝ, ‖|Function.eval c z|‖ₑ ∂Measure.pi (fun _ => gaussianReal 0 1)) < ⊤
        have hM : Measurable (fun t : ℝ => ‖|t|‖ₑ) := by
          have hEq : (fun t : ℝ => ‖|t|‖ₑ) = fun t : ℝ => ENNReal.ofReal |t| := by
            funext t; rw [Real.enorm_eq_ofReal_abs, abs_abs]
          rw [hEq]; exact continuous_abs.measurable.ennreal_ofReal
        rw [← lintegral_map hM (measurable_pi_apply c), hEv.map_eq]; exact h1.2
      have hIntL : Integrable (fun W => F W * (W c : ℂ)) γ :=
        (hEachAbs.const_mul CF).mono'
          (hFCD.continuous.mul (Complex.continuous_ofReal.comp (continuous_apply c))).aestronglyMeasurable
          (ae_of_all _ fun W => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hFB0 W) (abs_nonneg _))
      have hP1 : ‖(Pi.single c (1 : ℝ) : HermitianCoordinate n → ℝ)‖ ≤ 1 := by
        rw [Pi.norm_def]
        exact_mod_cast (Finset.sup_le fun j _ => by rw [Pi.single_apply]; split_ifs <;> simp :
          (Finset.univ.sup fun j : HermitianCoordinate n => ‖(Pi.single c (1 : ℝ) : HermitianCoordinate n → ℝ) j‖₊) ≤ 1)
      have hIntR : Integrable (fun W => fderiv ℝ F W (Pi.single c (1 : ℝ))) γ :=
        (integrable_const CF).mono'
          (((ContDiff.fderiv_right (m := 0) hFCD (by norm_num)).continuous).clm_apply continuous_const).aestronglyMeasurable
          (ae_of_all _ fun W =>
            (ContinuousLinearMap.le_opNorm _ _).trans
              ((mul_le_mul_of_nonneg_right (hFB1 W) (norm_nonneg _)).trans
                ((mul_le_mul_of_nonneg_left hP1 hCF).trans (by rw [mul_one]))))
      apply Complex.ext
      · change Complex.reCLM (∫ W, F W * (W c : ℂ) ∂γ) = Complex.reCLM (∫ W, fderiv ℝ F W (Pi.single c (1 : ℝ)) ∂γ)
        rw [← Complex.reCLM.integral_comp_comm hIntL, ← Complex.reCLM.integral_comp_comm hIntR]
        have hRe : (fun W => (F W * (W c : ℂ)).re) = fun W => (F W).re * W c := by
          funext W; simp
        have hDRe (W : HermitianCoordinate n → ℝ) :
            (fderiv ℝ F W (Pi.single c (1 : ℝ))).re = fderiv ℝ (fun V => (F V).re) W (Pi.single c (1 : ℝ)) := by
          have h1 := (Complex.reCLM.hasFDerivAt.comp W ((hFCD.differentiable one_ne_zero W).hasFDerivAt)).fderiv
          change _ = fderiv ℝ (Complex.reCLM ∘ F) W _; rw [h1]; rfl
        change (∫ W, (F W * (W c : ℂ)).re ∂γ) = ∫ W, (fderiv ℝ F W (Pi.single c (1 : ℝ))).re ∂γ
        rw [hRe]; simp_rw [hDRe]
        exact gaussian_ibp_vec hCF (Complex.reCLM.contDiff.comp hFCD)
          (fun W => (Complex.abs_re_le_norm _).trans (hFB0 W))
          (fun W => by
            have h1 := (Complex.reCLM.hasFDerivAt.comp W ((hFCD.differentiable one_ne_zero W).hasFDerivAt)).fderiv
            change ‖fderiv ℝ (Complex.reCLM ∘ F) W‖ ≤ CF; rw [h1]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_mul hReOp (hFB1 W) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))) c
      · change Complex.imCLM (∫ W, F W * (W c : ℂ) ∂γ) = Complex.imCLM (∫ W, fderiv ℝ F W (Pi.single c (1 : ℝ)) ∂γ)
        rw [← Complex.imCLM.integral_comp_comm hIntL, ← Complex.imCLM.integral_comp_comm hIntR]
        have hIm : (fun W => (F W * (W c : ℂ)).im) = fun W => (F W).im * W c := by
          funext W; simp
        have hDIm (W : HermitianCoordinate n → ℝ) :
            (fderiv ℝ F W (Pi.single c (1 : ℝ))).im = fderiv ℝ (fun V => (F V).im) W (Pi.single c (1 : ℝ)) := by
          have h1 := (Complex.imCLM.hasFDerivAt.comp W ((hFCD.differentiable one_ne_zero W).hasFDerivAt)).fderiv
          change _ = fderiv ℝ (Complex.imCLM ∘ F) W _; rw [h1]; rfl
        change (∫ W, (F W * (W c : ℂ)).im ∂γ) = ∫ W, (fderiv ℝ F W (Pi.single c (1 : ℝ))).im ∂γ
        rw [hIm]; simp_rw [hDIm]
        exact gaussian_ibp_vec hCF (Complex.imCLM.contDiff.comp hFCD)
          (fun W => (Complex.abs_im_le_norm _).trans (hFB0 W))
          (fun W => by
            have h1 := (Complex.imCLM.hasFDerivAt.comp W ((hFCD.differentiable one_ne_zero W).hasFDerivAt)).fderiv
            change ‖fderiv ℝ (Complex.imCLM ∘ F) W‖ ≤ CF; rw [h1]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_mul hImOp (hFB1 W) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))) c
    -- For each diagonal index `a : Fin n`, establish the Pastur identity
    have hDiagId (a : Fin n) :
        (z - (d a : ℂ) - (dt : ℂ) * mBar) * (∫ W, gueResolvent d s z W a a ∂γ) =
          1 + (dt : ℂ) * ∫ W, (mH W - mBar) * gueResolvent d s z W a a ∂γ := by
      have hResId (W : HermitianCoordinate n → ℝ) :
          (z - (d a : ℂ)) * gueResolvent d s z W a a -
            ∑ c : HermitianCoordinate n, (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a * (W c : ℂ) = 1 := by
        obtain ⟨_, hMul, _, _⟩ := gueResolvent_spectral d s hz W
        have hAA := congrFun (congrFun hMul a) a
        rw [Matrix.one_apply_eq, gueDeformedHermitian_val, hermitianOfCoordinates_eq_sum_gueBasisMat] at hAA
        have hExpand : ((z • (1 : Matrix (Fin n) (Fin n) ℂ) -
            (Matrix.diagonal (fun i => (d i : ℂ)) +
              (s : ℂ) • ∑ c : HermitianCoordinate n, (W c : ℂ) • gueBasisMat c)) *
            gueResolvent d s z W) a a =
            (z - (d a : ℂ)) * gueResolvent d s z W a a -
            ∑ c : HermitianCoordinate n, (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a * (W c : ℂ) := by
          rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
            Matrix.sum_mul]
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
            smul_eq_mul, Matrix.diagonal_mul]
          rw [Finset.mul_sum]
          have hSumEq : (∑ c : HermitianCoordinate n,
              (s : ℂ) * (((W c : ℂ) • gueBasisMat c) * gueResolvent d s z W) a a) =
              ∑ c : HermitianCoordinate n, (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a * (W c : ℂ) := by
            apply Finset.sum_congr rfl; intro c _
            rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring
          rw [hSumEq]; ring
        rw [← hExpand]; exact hAA
      have hTermIBP (c : HermitianCoordinate n) :
          (∫ W, (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a * (W c : ℂ) ∂γ) =
          ∫ W, (s : ℂ) ^ 2 * (gueBasisMat c * gueResolvent d s z W * gueBasisMat c * gueResolvent d s z W) a a ∂γ := by
        let Fc (W : HermitianCoordinate n → ℝ) : ℂ := (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a
        have hFcEq : Fc = fun W => ∑ l : Fin n, ((s : ℂ) * gueBasisMat c a l) * gueResolvent d s z W l a := by
          funext W; dsimp only [Fc]; rw [Matrix.mul_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l _; ring
        have hFcCD : ContDiff ℝ 1 Fc := by
          rw [hFcEq]
          exact ContDiff.sum fun l _ => contDiff_const.mul ((hEntryCD l a).1.of_le (by norm_num))
        have hFcBnd : ∃ CF : ℝ, 0 ≤ CF ∧ (∀ W, ‖Fc W‖ ≤ CF) ∧ (∀ W, ‖fderiv ℝ Fc W‖ ≤ CF) := by
          choose Cl hCl0 hClB0 hClB1 using fun l : Fin n => (hEntryCD l a).2
          let CF := ∑ l : Fin n, ‖(s : ℂ) * gueBasisMat c a l‖ * Cl l
          refine ⟨CF, Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _) (hCl0 l), fun W => ?_, fun W => ?_⟩
          · rw [hFcEq]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hClB0 l W) (norm_nonneg _))
          · have hD : HasFDerivAt Fc (∑ l : Fin n, ((s : ℂ) * gueBasisMat c a l) •
                fderiv ℝ (fun V => gueResolvent d s z V l a) W) W := by
              rw [hFcEq]
              exact HasFDerivAt.fun_sum fun l _ =>
                (((hEntryCD l a).1.differentiable (by norm_num) W).hasFDerivAt).const_mul _
            rw [hD.fderiv]
            refine ContinuousLinearMap.opNorm_le_bound _
              (Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _) (hCl0 l)) fun h => ?_
            simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
            calc ‖∑ l : Fin n, (s : ℂ) * gueBasisMat c a l * fderiv ℝ (fun V => gueResolvent d s z V l a) W h‖
                ≤ ∑ l : Fin n, ‖(s : ℂ) * gueBasisMat c a l * fderiv ℝ (fun V => gueResolvent d s z V l a) W h‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ l : Fin n, (‖(s : ℂ) * gueBasisMat c a l‖ * Cl l) * ‖h‖ :=
                  Finset.sum_le_sum fun l _ => by
                    rw [norm_mul, mul_assoc]
                    exact mul_le_mul_of_nonneg_left
                      ((ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right (hClB1 l W) (norm_nonneg h)))
                      (norm_nonneg _)
              _ = CF * ‖h‖ := (Finset.sum_mul _ _ _).symm
        obtain ⟨CF, hCF0, hCFB0, hCFB1⟩ := hFcBnd
        rw [hCIBP Fc CF hCF0 hFcCD hCFB0 hCFB1 c]
        apply integral_congr_ae (ae_of_all _ fun W => ?_)
        have hD : HasFDerivAt Fc (∑ l : Fin n, ((s : ℂ) * gueBasisMat c a l) •
            fderiv ℝ (fun V => gueResolvent d s z V l a) W) W := by
          rw [hFcEq]
          exact HasFDerivAt.fun_sum fun l _ =>
            (((hEntryCD l a).1.differentiable (by norm_num) W).hasFDerivAt).const_mul _
        rw [hD.fderiv]
        simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        have hEach (l : Fin n) : fderiv ℝ (fun V => gueResolvent d s z V l a) W (Pi.single c (1 : ℝ)) =
            (s : ℂ) * (gueResolvent d s z W * gueBasisMat c * gueResolvent d s z W) l a := by
          rw [(hasFDerivAt_gueResolvent_entry d s hz W l a).fderiv]; rfl
        simp_rw [hEach]
        rw [Matrix.mul_assoc (gueBasisMat c), Matrix.mul_assoc (gueBasisMat c),
          Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _; rw [Matrix.mul_assoc]; ring
      have hIntTerm (c : HermitianCoordinate n) :
          Integrable (fun W => (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a * (W c : ℂ)) γ := by
        have hEachAbs : Integrable (fun W : HermitianCoordinate n → ℝ => |W c|) γ := by
          have hEv := measurePreserving_eval (fun _ : HermitianCoordinate n => gaussianReal 0 1) c
          have h1 : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) := by
            simpa only [Real.norm_eq_abs, id_eq] using ((memLp_id_gaussianReal 2).integrable one_le_two).norm
          refine ⟨(continuous_abs.comp (continuous_apply c)).aestronglyMeasurable, ?_⟩
          change (∫⁻ z : HermitianCoordinate n → ℝ, ‖|Function.eval c z|‖ₑ ∂Measure.pi (fun _ => gaussianReal 0 1)) < ⊤
          have hM : Measurable (fun t : ℝ => ‖|t|‖ₑ) := by
            have hEq : (fun t : ℝ => ‖|t|‖ₑ) = fun t : ℝ => ENNReal.ofReal |t| := by
              funext t; rw [Real.enorm_eq_ofReal_abs, abs_abs]
            rw [hEq]; exact continuous_abs.measurable.ennreal_ofReal
          rw [← lintegral_map hM (measurable_pi_apply c), hEv.map_eq]; exact h1.2
        have hFcCont : Continuous (fun W => (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a) := by
          have hEq : (fun W => (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a) =
              fun W => ∑ l : Fin n, ((s : ℂ) * gueBasisMat c a l) * gueResolvent d s z W l a := by
            funext W; rw [Matrix.mul_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
          rw [hEq]
          exact continuous_finsetSum _ fun l _ => continuous_const.mul (hEntryCD l a).1.continuous
        let B := ∑ l : Fin n, ‖(s : ℂ) * gueBasisMat c a l‖ * (1 / z.im)
        refine (hEachAbs.const_mul B).mono'
          (hFcCont.mul (Complex.continuous_ofReal.comp (continuous_apply c))).aestronglyMeasurable
          (ae_of_all _ fun W => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by
          rw [← mul_assoc, norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_gueResolvent_entry_le d s hz W l a) (norm_nonneg _))
      have hIntRHS (c : HermitianCoordinate n) :
          Integrable (fun W => (s : ℂ) ^ 2 *
            (gueBasisMat c * gueResolvent d s z W * gueBasisMat c * gueResolvent d s z W) a a) γ := by
        have hCont : Continuous (fun W => (s : ℂ) ^ 2 *
            (gueBasisMat c * gueResolvent d s z W * gueBasisMat c * gueResolvent d s z W) a a) := by
          simp only [Matrix.mul_apply]
          exact continuous_const.mul (continuous_finsetSum _ fun p _ =>
            (continuous_finsetSum _ fun q _ =>
              (continuous_finsetSum _ fun r _ =>
                continuous_const.mul (hEntryCD r q).1.continuous).mul continuous_const).mul
              (hEntryCD p a).1.continuous)
        have hB : ∃ B : ℝ, ∀ W, ‖(s : ℂ) ^ 2 *
            (gueBasisMat c * gueResolvent d s z W * gueBasisMat c * gueResolvent d s z W) a a‖ ≤ B := by
          let B_c := ∑ i : Fin n, ∑ j : Fin n, ‖gueBasisMat c i j‖
          refine ⟨s ^ 2 * (n : ℝ) ^ 3 * (B_c ^ 2 * (1 / z.im) ^ 2), fun W => ?_⟩
          have hEc (i j : Fin n) : ‖gueBasisMat c i j‖ ≤ B_c :=
            (Finset.single_le_sum (f := fun j' => ‖gueBasisMat c i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
              (Finset.single_le_sum (f := fun i' => ∑ j', ‖gueBasisMat c i' j'‖)
                (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
          have hBc0 : 0 ≤ B_c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
          have hMul2 : ∀ (X Y : Matrix (Fin n) (Fin n) ℂ) (BX BY : ℝ),
              0 ≤ BX → 0 ≤ BY → (∀ i j, ‖X i j‖ ≤ BX) → (∀ i j, ‖Y i j‖ ≤ BY) →
              ∀ i j, ‖(X * Y) i j‖ ≤ (n : ℝ) * (BX * BY) := fun X Y BX BY hBX hBY hX hY i j => by
            rw [Matrix.mul_apply]
            calc ‖∑ l : Fin n, X i l * Y l j‖
                ≤ ∑ l : Fin n, ‖X i l * Y l j‖ := norm_sum_le _ _
              _ ≤ ∑ _ : Fin n, BX * BY := Finset.sum_le_sum fun l _ => by
                  rw [norm_mul]; exact mul_le_mul (hX i l) (hY l j) (norm_nonneg _) hBX
              _ = (n : ℝ) * (BX * BY) := by simp
          have h1 := hMul2 (gueBasisMat c) (gueResolvent d s z W) B_c (1 / z.im) hBc0 (by positivity)
            hEc (norm_gueResolvent_entry_le d s hz W)
          have h2 := hMul2 _ (gueBasisMat c) _ B_c (by positivity) hBc0 h1 hEc
          have h3 := hMul2 _ (gueResolvent d s z W) _ (1 / z.im) (by positivity) (by positivity) h2
            (norm_gueResolvent_entry_le d s hz W) a a
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg s)).trans_eq (by ring)
        obtain ⟨B, hB⟩ := hB
        exact (integrable_const B).mono' hCont.aestronglyMeasurable (ae_of_all _ hB)
      -- Integrate `hResId` over `γ`
      have hIntRes : (z - (d a : ℂ)) * (∫ W, gueResolvent d s z W a a ∂γ) -
          (dt : ℂ) * (∫ W, mH W * gueResolvent d s z W a a ∂γ) = 1 := by
        have hSumInt : (∫ W, ∑ c : HermitianCoordinate n,
            (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a * (W c : ℂ) ∂γ) =
            (dt : ℂ) * ∫ W, mH W * gueResolvent d s z W a a ∂γ := by
          rw [integral_finsetSum Finset.univ fun c _ => hIntTerm c]
          simp_rw [hTermIBP]
          rw [← integral_finsetSum Finset.univ fun c _ => hIntRHS c, ← integral_const_mul]
          apply integral_congr_ae (ae_of_all _ fun W => ?_)
          rw [← Finset.mul_sum]
          have hSumMat : (∑ c : HermitianCoordinate n,
              (gueBasisMat c * gueResolvent d s z W * gueBasisMat c * gueResolvent d s z W) a a) =
              (gueResolvent d s z W).trace * gueResolvent d s z W a a := by
            rw [← Matrix.sum_apply, ← Finset.sum_mul, sum_gueBasisMat_mul_mul, Matrix.smul_mul,
              Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
          rw [hSumMat]
          dsimp only [mH]
          have hKs : (s : ℂ) ^ 2 = (dt : ℂ) * ((1 / (k : ℝ)) : ℂ) := by
            rw [← Complex.ofReal_pow, hsSq]; push_cast; ring
          rw [hKs]; ring
        have h1 : (∫ W, ((z - (d a : ℂ)) * gueResolvent d s z W a a -
            ∑ c : HermitianCoordinate n, (s : ℂ) * (gueBasisMat c * gueResolvent d s z W) a a * (W c : ℂ)) ∂γ) = 1 := by
          simp_rw [hResId]; simp
        rw [integral_sub ((hIntEntry a a).const_mul _) (integrable_finsetSum Finset.univ fun c _ => hIntTerm c),
          integral_const_mul, hSumInt] at h1
        exact h1
      have hIntMR : Integrable (fun W => mH W * gueResolvent d s z W a a) γ :=
        (integrable_const (Cm * (1 / z.im))).mono'
          (hCD_mH.continuous.mul (hEntryCD a a).1.continuous).aestronglyMeasurable
          (ae_of_all _ fun W => by
            rw [norm_mul]; exact mul_le_mul (hCmB0 W) (norm_gueResolvent_entry_le d s hz W a a)
              (norm_nonneg _) hCm0)
      have hCov : (∫ W, mH W * gueResolvent d s z W a a ∂γ) =
          mBar * (∫ W, gueResolvent d s z W a a ∂γ) + ∫ W, (mH W - mBar) * gueResolvent d s z W a a ∂γ := by
        have hEq : (fun W => mH W * gueResolvent d s z W a a) =
            fun W => mBar * gueResolvent d s z W a a + (mH W - mBar) * gueResolvent d s z W a a := by
          funext W; ring
        have hIntSub : Integrable (fun W => (mH W - mBar) * gueResolvent d s z W a a) γ :=
          (hIntMR.sub ((hIntEntry a a).const_mul mBar)).congr (ae_of_all _ fun W => by
            simp only [Pi.sub_apply]; ring)
        rw [hEq, integral_add ((hIntEntry a a).const_mul _) hIntSub, integral_const_mul]
      rw [hCov] at hIntRes
      linear_combination hIntRes
    -- Divide each `hDiagId a` by `z - d a - dt * mBar` and average `(1/k) ∑ a`
    have hDenIm (a : Fin n) : z.im ≤ (z - (d a : ℂ) - (dt : ℂ) * mBar).im := by
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
      nlinarith [hdt, hmBarIm]
    have hDenNorm (a : Fin n) : z.im ≤ ‖z - (d a : ℂ) - (dt : ℂ) * mBar‖ :=
      (hDenIm a).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hDenNe (a : Fin n) : z - (d a : ℂ) - (dt : ℂ) * mBar ≠ 0 := fun h => by
      have := hDenNorm a; rw [h, norm_zero] at this; linarith
    have hEachErr (a : Fin n) :
        ‖(∫ W, gueResolvent d s z W a a ∂γ) - (z - (d a : ℂ) - (dt : ℂ) * mBar)⁻¹‖ ≤
          dt * Real.sqrt (dt * M) / ((k : ℝ) * z.im ^ 4) := by
      have hEq : (∫ W, gueResolvent d s z W a a ∂γ) - (z - (d a : ℂ) - (dt : ℂ) * mBar)⁻¹ =
          (z - (d a : ℂ) - (dt : ℂ) * mBar)⁻¹ *
            ((dt : ℂ) * ∫ W, (mH W - mBar) * gueResolvent d s z W a a ∂γ) := by
        have h1 := congrArg (fun w => (z - (d a : ℂ) - (dt : ℂ) * mBar)⁻¹ * w) (hDiagId a)
        rw [← mul_assoc, inv_mul_cancel₀ (hDenNe a), one_mul, mul_add, mul_one] at h1
        rw [h1]; ring
      rw [hEq, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdt]
      have hIntCov : ‖∫ W, (mH W - mBar) * gueResolvent d s z W a a ∂γ‖ ≤
          (1 / z.im) * Real.sqrt (∫ W, ‖mH W - mBar‖ ^ 2 ∂γ) := by
        have hIntNorm : Integrable (fun W => ‖mH W - mBar‖) γ :=
          (integrable_const (Cm + ‖mBar‖)).mono'
            (hCD_mH.continuous.sub continuous_const).norm.aestronglyMeasurable
            (ae_of_all _ fun W => by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              exact (norm_sub_le _ _).trans (add_le_add (hCmB0 W) le_rfl))
        have hIntSq : Integrable (fun W => ‖mH W - mBar‖ ^ 2) γ :=
          (integrable_const ((Cm + ‖mBar‖) ^ 2)).mono'
            ((hCD_mH.continuous.sub continuous_const).norm.pow 2).aestronglyMeasurable
            (ae_of_all _ fun W => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sub_le _ _).trans (add_le_add (hCmB0 W) le_rfl)) 2)
        have hJensen : (∫ W, ‖mH W - mBar‖ ∂γ) ^ 2 ≤ ∫ W, ‖mH W - mBar‖ ^ 2 ∂γ := by
          set μ := ∫ W, ‖mH W - mBar‖ ∂γ
          have h0 : 0 ≤ ∫ W, (‖mH W - mBar‖ - μ) ^ 2 ∂γ := integral_nonneg fun _ => sq_nonneg _
          have hExp : (fun W => (‖mH W - mBar‖ - μ) ^ 2) = fun W => (‖mH W - mBar‖ ^ 2 - (2 * μ) * ‖mH W - mBar‖) + μ ^ 2 := by
            funext W; ring
          have hSub : Integrable (fun W => ‖mH W - mBar‖ ^ 2 - (2 * μ) * ‖mH W - mBar‖) γ :=
            hIntSq.sub (hIntNorm.const_mul (2 * μ))
          rw [hExp, integral_add hSub (integrable_const _),
            integral_sub hIntSq (hIntNorm.const_mul (2 * μ)), integral_const_mul, integral_const] at h0
          simp only [smul_eq_mul, measureReal_univ_eq_one, one_mul] at h0
          nlinarith only [h0]
        have hIntL1 : (∫ W, ‖mH W - mBar‖ ∂γ) ≤ Real.sqrt (∫ W, ‖mH W - mBar‖ ^ 2 ∂γ) := by
          have h1 := Real.sqrt_le_sqrt hJensen
          rwa [Real.sqrt_sq (integral_nonneg fun _ => norm_nonneg _)] at h1
        have hIntProd : Integrable (fun W => ‖(mH W - mBar) * gueResolvent d s z W a a‖) γ :=
          (integrable_const ((Cm + ‖mBar‖) * (1 / z.im))).mono'
            ((hCD_mH.continuous.sub continuous_const).mul (hEntryCD a a).1.continuous).norm.aestronglyMeasurable
            (ae_of_all _ fun W => by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul]
              exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hCmB0 W) le_rfl))
                (norm_gueResolvent_entry_le d s hz W a a) (norm_nonneg _) (by positivity))
        calc ‖∫ W, (mH W - mBar) * gueResolvent d s z W a a ∂γ‖
            ≤ ∫ W, ‖(mH W - mBar) * gueResolvent d s z W a a‖ ∂γ := norm_integral_le_integral_norm _
          _ ≤ ∫ W, (1 / z.im) * ‖mH W - mBar‖ ∂γ :=
              integral_mono hIntProd (hIntNorm.const_mul _) fun W => by
                rw [norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (norm_gueResolvent_entry_le d s hz W a a) (norm_nonneg _)
          _ = (1 / z.im) * ∫ W, ‖mH W - mBar‖ ∂γ := integral_const_mul _ _
          _ ≤ (1 / z.im) * Real.sqrt (∫ W, ‖mH W - mBar‖ ^ 2 ∂γ) :=
              mul_le_mul_of_nonneg_left hIntL1 (by positivity)
      have hSqVar : Real.sqrt (∫ W, ‖mH W - mBar‖ ^ 2 ∂γ) ≤ Real.sqrt (dt * M) / ((k : ℝ) * z.im ^ 2) := by
        refine (Real.sqrt_le_sqrt hVarBound).trans_eq ?_
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hkR.le,
          show z.im ^ 4 = (z.im ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      have hInvLe : ‖z - (d a : ℂ) - (dt : ℂ) * mBar‖⁻¹ ≤ 1 / z.im := by
        rw [one_div]; exact inv_anti₀ hz (hDenNorm a)
      calc ‖z - (d a : ℂ) - (dt : ℂ) * mBar‖⁻¹ * (dt * ‖∫ W, (mH W - mBar) * gueResolvent d s z W a a ∂γ‖)
          ≤ (1 / z.im) * (dt * ((1 / z.im) * (Real.sqrt (dt * M) / ((k : ℝ) * z.im ^ 2)))) := by
            refine mul_le_mul hInvLe (mul_le_mul_of_nonneg_left (hIntCov.trans
              (mul_le_mul_of_nonneg_left hSqVar (by positivity))) hdt.le)
              (by positivity) (by positivity)
        _ = dt * Real.sqrt (dt * M) / ((k : ℝ) * z.im ^ 4) := by field_simp [hkR.ne', hz.ne']
    have hmBarEq : mBar = ((1 / (k : ℝ)) : ℂ) * ∑ a : Fin n, ∫ W, gueResolvent d s z W a a ∂γ := by
      dsimp only [mBar, mH]
      have hEq : (fun W => ((1 / (k : ℝ)) : ℂ) * (gueResolvent d s z W).trace) =
          fun W => ((1 / (k : ℝ)) : ℂ) * ∑ a : Fin n, gueResolvent d s z W a a := rfl
      rw [hEq, integral_const_mul, integral_finsetSum Finset.univ fun a _ => hIntEntry a a]
    conv_lhs => arg 1; arg 1; rw [hmBarEq]
    rw [← mul_sub, ← Finset.sum_sub_distrib, hCastK, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hkR)]
    calc (1 / (k : ℝ)) * ‖∑ a : Fin n, ((∫ W, gueResolvent d s z W a a ∂γ) - (z - (d a : ℂ) - (dt : ℂ) * mBar)⁻¹)‖
        ≤ (1 / (k : ℝ)) * ∑ a : Fin n, ‖(∫ W, gueResolvent d s z W a a ∂γ) - (z - (d a : ℂ) - (dt : ℂ) * mBar)⁻¹‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (k : ℝ)) * ∑ _ : Fin n, (dt * Real.sqrt (dt * M) / ((k : ℝ) * z.im ^ 4)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hEachErr a) (by positivity)
      _ = dt * M * Real.sqrt (dt * M) / ((k : ℝ) * z.im ^ 4) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [M]; field_simp [hkR.ne', hz.ne']
  exact ⟨hmBarIm, hVarBound, hPastur⟩

end GUEPastur

/-! ### Part 5: Stieltjes–Perron Arctan Inversion and `W₁` Tail-to-Quantile Inequality -/

section StieltjesInversion

private theorem continuous_poisson_density {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Continuous (fun x : ℝ => b / ((x - t) ^ 2 + b ^ 2)) := by
  have hSub : Continuous (fun x : ℝ => x - t) := by
    simpa only [sub_eq_add_neg, id_eq] using! (continuous_id : Continuous (id : ℝ → ℝ)).add_const (-t)
  exact continuous_const.div ((hSub.pow 2).add_const (b ^ 2))
    fun x => (add_pos_of_nonneg_of_pos (sq_nonneg (x - t)) (sq_pos_of_pos hb)).ne'

/-- Elementary arctan-Poisson integral identity:
`(1 / π) ∫_u^v b / ((x - t)² + b²) dx = (1 / π) (arctan((v - t) / b) - arctan((u - t) / b))`. -/
theorem integral_poisson_eq_arctan_sub {b : ℝ} (hb : 0 < b) (u v t : ℝ) :
    (1 / Real.pi) * (∫ x in u..v, b / ((x - t) ^ 2 + b ^ 2)) =
      (1 / Real.pi) * (Real.arctan ((v - t) / b) - Real.arctan ((u - t) / b)) := by
  congr 1
  have hDeriv (x : ℝ) : HasDerivAt (fun y : ℝ => Real.arctan ((y - t) / b)) (b / ((x - t) ^ 2 + b ^ 2)) x := by
    have hLin : HasDerivAt (fun y : ℝ => (y - t) / b) (1 / b) x := by
      simpa using ((hasDerivAt_id x).sub_const t).div_const b
    have hComp := (Real.hasDerivAt_arctan ((x - t) / b)).comp x hLin
    have hValue : b / ((x - t) ^ 2 + b ^ 2) =
        1 / (1 + ((x - t) / b) ^ 2) * (1 / b) := by
      have hDen : (x - t) ^ 2 + b ^ 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb)).ne'
      have hDen2 : 1 + ((x - t) / b) ^ 2 ≠ 0 := by positivity
      field_simp [hb.ne', hDen, hDen2] <;> ring
    rw [hValue]
    simpa only [Function.comp_def] using! hComp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x)
    ((continuous_poisson_density hb t).intervalIntegrable u v)

/-- Elementary upper bound `π / 2 - arctan(w) ≤ 1 / w` for `w > 0`. -/
theorem pi_div_two_sub_arctan_le {w : ℝ} (hw : 0 < w) :
    Real.pi / 2 - Real.arctan w ≤ 1 / w := by
  have hEq : Real.pi / 2 - Real.arctan w = Real.arctan (1 / w) := by
    rw [one_div, Real.arctan_inv_of_pos hw]
  rw [hEq]
  -- `arctan u ≤ u` for `u ≥ 0` since `(u - arctan u)' = 1 - 1/(1+u²) ≥ 0`
  have hMono : MonotoneOn (fun u : ℝ => u - Real.arctan u) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (fun u _ => ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)).differentiableAt.differentiableWithinAt)
      (fun u _ => ?_)
    have hD : HasDerivAt (fun x : ℝ => x - Real.arctan x) (1 - 1 / (1 + u ^ 2)) u :=
      (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
    rw [hD.deriv]
    have h1 : 1 / (1 + u ^ 2) ≤ 1 := by
      rw [one_div]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
    linarith only [h1]
  have h0 := hMono (show (0 : ℝ) ∈ Ici 0 from show (0 : ℝ) ≤ 0 from le_rfl)
    (show 1 / w ∈ Ici 0 from div_nonneg zero_le_one hw.le) (by positivity)
  simp only [Real.arctan_zero, sub_zero] at h0
  linarith only [h0]

/-- Arctan-smoothed indicator `φ_{u, v, b}(t) := (1 / π) (arctan((v - t) / b) - arctan((u - t) / b))`. -/
def arctanWindow (b u v t : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arctan ((v - t) / b) - Real.arctan ((u - t) / b))

theorem arctanWindow_bounds {b u v : ℝ} (hb : 0 < b) (huv : u ≤ v) (t : ℝ) :
    0 ≤ arctanWindow b u v t ∧ arctanWindow b u v t ≤ 1 := by
  unfold arctanWindow
  constructor
  · refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.arctan_mono ?_))
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  · have h1 := Real.arctan_lt_pi_div_two ((v - t) / b)
    have h2 := Real.neg_pi_div_two_lt_arctan ((u - t) / b)
    have hDiff : Real.arctan ((v - t) / b) - Real.arctan ((u - t) / b) ≤ Real.pi := by linarith
    rw [one_div, inv_mul_le_iff₀ Real.pi_pos, mul_one]; exact hDiff

theorem arctanWindow_ge_of_mem {b u v η t : ℝ} (hb : 0 < b) (hη : 0 < η)
    (hL : u + η ≤ t) (hR : t ≤ v - η) :
    1 - 2 * b / (Real.pi * η) ≤ arctanWindow b u v t := by
  unfold arctanWindow
  have h1 : Real.pi / 2 - Real.arctan ((v - t) / b) ≤ b / η := by
    have hpos : 0 < (v - t) / b := div_pos (by linarith) hb
    refine (pi_div_two_sub_arctan_le hpos).trans ?_
    rw [one_div_div]
    exact div_le_div_of_nonneg_left hb.le hη (by linarith)
  have h2 : Real.pi / 2 + Real.arctan ((u - t) / b) ≤ b / η := by
    have hEq : Real.arctan ((u - t) / b) = -Real.arctan ((t - u) / b) := by
      rw [← Real.arctan_neg]; congr 1; ring
    rw [hEq, ← sub_eq_add_neg]
    have hpos : 0 < (t - u) / b := div_pos (by linarith) hb
    refine (pi_div_two_sub_arctan_le hpos).trans ?_
    rw [one_div_div]
    exact div_le_div_of_nonneg_left hb.le hη (by linarith)
  have hDiff : Real.pi - 2 * (b / η) ≤ Real.arctan ((v - t) / b) - Real.arctan ((u - t) / b) := by
    linarith
  calc 1 - 2 * b / (Real.pi * η)
      = (1 / Real.pi) * (Real.pi - 2 * (b / η)) := by field_simp [Real.pi_pos.ne', hη.ne']
    _ ≤ (1 / Real.pi) * (Real.arctan ((v - t) / b) - Real.arctan ((u - t) / b)) :=
        mul_le_mul_of_nonneg_left hDiff (by positivity)

theorem arctanWindow_le_of_not_mem {b u v η t : ℝ} (hb : 0 < b) (hη : 0 < η) (huv : u ≤ v)
    (hOut : t ≤ u - η ∨ v + η ≤ t) :
    arctanWindow b u v t ≤ b / (Real.pi * η) := by
  unfold arctanWindow
  rcases hOut with hL | hR
  · have hPos : 0 < (u - t) / b := div_pos (by linarith) hb
    have h1 := Real.arctan_lt_pi_div_two ((v - t) / b)
    have h2 : Real.pi / 2 - Real.arctan ((u - t) / b) ≤ b / η := by
      refine (pi_div_two_sub_arctan_le hPos).trans ?_
      rw [one_div_div]; exact div_le_div_of_nonneg_left hb.le hη (by linarith)
    have hDiff : Real.arctan ((v - t) / b) - Real.arctan ((u - t) / b) ≤ b / η := by linarith
    calc (1 / Real.pi) * (Real.arctan ((v - t) / b) - Real.arctan ((u - t) / b))
        ≤ (1 / Real.pi) * (b / η) := mul_le_mul_of_nonneg_left hDiff (by positivity)
      _ = b / (Real.pi * η) := by ring
  · have hPos : 0 < (t - v) / b := div_pos (by linarith) hb
    have h1 := Real.neg_pi_div_two_lt_arctan ((u - t) / b)
    have h2 : Real.pi / 2 + Real.arctan ((v - t) / b) ≤ b / η := by
      have hEq : Real.arctan ((v - t) / b) = -Real.arctan ((t - v) / b) := by
        rw [← Real.arctan_neg]; congr 1; ring
      rw [hEq, ← sub_eq_add_neg]
      refine (pi_div_two_sub_arctan_le hPos).trans ?_
      rw [one_div_div]; exact div_le_div_of_nonneg_left hb.le hη (by linarith)
    have hDiff : Real.arctan ((v - t) / b) - Real.arctan ((u - t) / b) ≤ b / η := by linarith
    calc (1 / Real.pi) * (Real.arctan ((v - t) / b) - Real.arctan ((u - t) / b))
        ≤ (1 / Real.pi) * (b / η) := mul_le_mul_of_nonneg_left hDiff (by positivity)
      _ = b / (Real.pi * η) := by ring

/-- **Stieltjes–Perron Tail Inversion** for compactly supported empirical measures:
if `x : Fin n → ℝ` lies in `[-R, R]`, `ρ : ℝ → ℝ` is nonnegative integrable supported in `[-R, R]`
with total mass `M = n / k`, and the imaginary part of the Stieltjes transform
`-(1/π) Im m_x(a + i b)` approximates `ρ(a)` in `L¹([-R - 2, R + 2])` within `δ_st`,
then `TallTailApprox η (tallEmpiricalTail k x) (fun z => ∫ t in Ici z, ρ t)` holds once
`δ_st + 2 * M * b / (π * η) ≤ η` (with `R_box := R + 1 + η`). -/
theorem tallTailApprox_of_stieltjes_L1_close {n k : ℕ} (hk : 0 < k)
    {x : Fin n → ℝ} {ρ : ℝ → ℝ} {R b η δ_st : ℝ}
    (hR : 0 ≤ R) (hb : 0 < b) (hη : 0 < η)
    (hxBnd : ∀ i : Fin n, |x i| ≤ R)
    (hρNN : ∀ t, 0 ≤ ρ t) (hρInt : Integrable ρ volume)
    (hρSupp : ∀ t, R < |t| → ρ t = 0)
    (hMass : (∫ t, ρ t) = (n : ℝ) / (k : ℝ))
    (hL1 : ∀ u ∈ Icc (-(R + η)) (R + η),
      |(1 / (k : ℝ)) * (∑ i : Fin n, arctanWindow b u (R + 1 + η) (x i)) -
        ∫ t in u..(R + 1 + η), ρ t| ≤ δ_st)
    (hTol : δ_st + 2 * ((n : ℝ) / (k : ℝ)) * b / (Real.pi * η) ≤ η) :
    TallTailApprox η (tallEmpiricalTail k x) (fun z => ∫ t in Ici z, ρ t) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let M : ℝ := (n : ℝ) / (k : ℝ)
  have hM0 : 0 ≤ M := by positivity
  let V : ℝ := R + 1 + η
  have hTailEq (z : ℝ) :
      tallEmpiricalTail k x z = (1 / (k : ℝ)) * ∑ i : Fin n, if z ≤ x i then (1 : ℝ) else 0 := by
    unfold tallEmpiricalTail
    rw [one_div, inv_mul_eq_div, Finset.sum_boole]
  have hTailZero (u : ℝ) (hu : R < u) : (∫ t in Ici u, ρ t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    exact hρSupp t (lt_of_lt_of_le (lt_of_lt_of_le hu ht) (le_abs_self t))
  have hTailFull (u : ℝ) (hu : u ≤ -R) : (∫ t in Ici u, ρ t) = M := by
    dsimp only [M]; rw [← hMass]
    have hCompl : (∫ t in (Ici u)ᶜ, ρ t) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hlt : t < u := not_le.mp ht
      exact hρSupp t (by rw [lt_abs]; right; linarith)
    have hAdd := integral_add_compl (s := Ici u) measurableSet_Ici hρInt
    linarith only [hAdd, hCompl]
  have hTailNN (u : ℝ) : 0 ≤ ∫ t in Ici u, ρ t :=
    setIntegral_nonneg measurableSet_Ici fun t _ => hρNN t
  have hTailLeM (u : ℝ) : (∫ t in Ici u, ρ t) ≤ M := by
    dsimp only [M]; rw [← hMass]
    exact setIntegral_le_integral hρInt (ae_of_all _ hρNN)
  have hIntEq (u : ℝ) (hu : u ≤ V) : (∫ t in u..V, ρ t) = ∫ t in Ici u, ρ t := by
    rw [intervalIntegral.integral_of_le hu, setIntegral_congr_set Ioc_ae_eq_Icc,
      ← Set.Ici_inter_Iic]
    have hSplit : (∫ t in Ici u, ρ t) =
        (∫ t in Ici u ∩ Iic V, ρ t) + ∫ t in Ici u ∩ (Iic V)ᶜ, ρ t := by
      have hDisj : Disjoint (Ici u ∩ Iic V) (Ici u ∩ (Iic V)ᶜ) :=
        disjoint_left.mpr fun t h1 h2 => h2.2 h1.2
      rw [← setIntegral_union hDisj
        (measurableSet_Ici.inter measurableSet_Iic.compl)
        hρInt.integrableOn hρInt.integrableOn, ← Set.inter_union_distrib_left,
        Set.union_compl_self, Set.inter_univ]
    have hZero : (∫ t in Ici u ∩ (Iic V)ᶜ, ρ t) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ⟨_, ht⟩ => ?_
      simp only [mem_compl_iff, mem_Iic, not_le] at ht
      have hVeq : V = R + 1 + η := rfl
      exact hρSupp t (lt_of_lt_of_le (by linarith only [ht, hVeq, hη]) (le_abs_self t))
    linarith only [hSplit, hZero]
  intro z
  by_cases hGt : R < z
  · have hEmp : tallEmpiricalTail k x z = 0 := by
      rw [hTailEq z]
      have hSum : (∑ i : Fin n, if z ≤ x i then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hi : x i ≤ R := (abs_le.mp (hxBnd i)).2
          exact if_neg (by linarith)
      rw [hSum, mul_zero]
    dsimp only
    rw [hEmp, hTailZero (z + η) (by linarith)]
    exact ⟨by linarith, by linarith [hTailNN (z - η)]⟩
  · by_cases hLt : z < -R
    · have hEmp : tallEmpiricalTail k x z = M := by
        rw [hTailEq z]
        have hSum : (∑ i : Fin n, if z ≤ x i then (1 : ℝ) else 0) = (n : ℝ) := by
          trans (∑ _ : Fin n, (1 : ℝ))
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hi : -R ≤ x i := (abs_le.mp (hxBnd i)).1
            exact if_pos (by linarith)
          · simp
        rw [hSum, one_div, inv_mul_eq_div]
      dsimp only
      rw [hEmp, hTailFull (z - η) (by linarith)]
      exact ⟨by linarith [hTailLeM (z + η)], by linarith⟩
    · have hzL : -R ≤ z := not_lt.mp hLt
      have hzR : z ≤ R := not_lt.mp hGt
      have hErrNN : 0 ≤ b / (Real.pi * η) := by positivity
      constructor
      · -- Lower bound: `tail_ρ (z + η) - η ≤ tail_x z`
        let u := z + η
        have huMem : u ∈ Icc (-(R + η)) (R + η) := ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
        have huV : u ≤ V := by dsimp only [u, V]; linarith
        have hApp := (abs_le.mp (hL1 u huMem)).1
        rw [hIntEq u huV] at hApp
        have hPt (i : Fin n) :
            arctanWindow b u V (x i) ≤ (if z ≤ x i then (1 : ℝ) else 0) + b / (Real.pi * η) := by
          by_cases hzx : z ≤ x i
          · rw [if_pos hzx]
            linarith [(arctanWindow_bounds hb huV (x i)).2]
          · rw [if_neg hzx, zero_add]
            have hOut : x i ≤ u - η ∨ V + η ≤ x i := Or.inl (by dsimp only [u]; linarith [not_le.mp hzx])
            exact arctanWindow_le_of_not_mem hb hη huV hOut
        have hSumLe :
            (1 / (k : ℝ)) * (∑ i : Fin n, arctanWindow b u V (x i)) ≤
              tallEmpiricalTail k x z + M * (b / (Real.pi * η)) := by
          rw [hTailEq z]
          calc (1 / (k : ℝ)) * (∑ i : Fin n, arctanWindow b u V (x i))
              ≤ (1 / (k : ℝ)) * (∑ i : Fin n, ((if z ≤ x i then (1 : ℝ) else 0) + b / (Real.pi * η))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPt i) (by positivity)
            _ = (1 / (k : ℝ)) * (∑ i : Fin n, if z ≤ x i then (1 : ℝ) else 0) +
                (1 / (k : ℝ)) * ((n : ℝ) * (b / (Real.pi * η))) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_add]
            _ = (1 / (k : ℝ)) * (∑ i : Fin n, if z ≤ x i then (1 : ℝ) else 0) + M * (b / (Real.pi * η)) := by
                dsimp only [M]; ring
        have hHalf : M * (b / (Real.pi * η)) ≤ 2 * M * b / (Real.pi * η) := by
          have : 0 ≤ M * (b / (Real.pi * η)) := mul_nonneg hM0 hErrNN
          calc M * (b / (Real.pi * η)) ≤ 2 * (M * (b / (Real.pi * η))) := by linarith
            _ = 2 * M * b / (Real.pi * η) := by ring
        linarith only [hApp, hSumLe, hHalf, hTol]
      · -- Upper bound: `tail_x z ≤ tail_ρ (z - η) + η`
        let u := z - η
        have huMem : u ∈ Icc (-(R + η)) (R + η) := ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
        have huV : u ≤ V := by dsimp only [u, V]; linarith
        have hApp := (abs_le.mp (hL1 u huMem)).2
        rw [hIntEq u huV] at hApp
        have hPt (i : Fin n) :
            (if z ≤ x i then (1 : ℝ) else 0) ≤ arctanWindow b u V (x i) + 2 * b / (Real.pi * η) := by
          by_cases hzx : z ≤ x i
          · rw [if_pos hzx]
            have hGe := arctanWindow_ge_of_mem hb hη (by dsimp only [u]; linarith : u + η ≤ x i)
              (by dsimp only [V]; linarith [(abs_le.mp (hxBnd i)).2] : x i ≤ V - η)
            linarith only [hGe]
          · rw [if_neg hzx]
            have h0 := (arctanWindow_bounds hb huV (x i)).1
            have h2 : 0 ≤ 2 * b / (Real.pi * η) := by positivity
            linarith only [h0, h2]
        have hSumLe :
            tallEmpiricalTail k x z ≤
              (1 / (k : ℝ)) * (∑ i : Fin n, arctanWindow b u V (x i)) + 2 * M * b / (Real.pi * η) := by
          rw [hTailEq z]
          calc (1 / (k : ℝ)) * (∑ i : Fin n, if z ≤ x i then (1 : ℝ) else 0)
              ≤ (1 / (k : ℝ)) * (∑ i : Fin n, (arctanWindow b u V (x i) + 2 * b / (Real.pi * η))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPt i) (by positivity)
            _ = (1 / (k : ℝ)) * (∑ i : Fin n, arctanWindow b u V (x i)) +
                (1 / (k : ℝ)) * ((n : ℝ) * (2 * b / (Real.pi * η))) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_add]
            _ = (1 / (k : ℝ)) * (∑ i : Fin n, arctanWindow b u V (x i)) + 2 * M * b / (Real.pi * η) := by
                dsimp only [M]; ring
        linarith only [hApp, hSumLe, hTol]

/-- Exact Stieltjes imaginary-part integral identity:
`(1 / k) ∑ i, arctanWindow b u v (x i) = ∫ a in u..v, -(1 / π) * Im((1 / k) ∑ i, (a + i b - x i)⁻¹)`. -/
theorem stieltjes_im_integral_eq_sum_arctanWindow {n k : ℕ} {b : ℝ} (hb : 0 < b) (u v : ℝ)
    (x : Fin n → ℝ) :
    (∫ a in u..v, -(1 / Real.pi) *
      (((1 / (k : ℝ) : ℂ) * ∑ i : Fin n, (((a : ℂ) + (b : ℂ) * Complex.I) - (x i : ℂ))⁻¹).im)) =
      (1 / (k : ℝ)) * (∑ i : Fin n, arctanWindow b u v (x i)) := by
  have hIm (a t : ℝ) :
      -((((a : ℂ) + (b : ℂ) * Complex.I) - (t : ℂ))⁻¹).im = b / ((a - t) ^ 2 + b ^ 2) := by
    rw [Complex.inv_im]
    have hRe : (((a : ℂ) + (b : ℂ) * Complex.I) - (t : ℂ)).re = a - t := by simp
    have hIm' : (((a : ℂ) + (b : ℂ) * Complex.I) - (t : ℂ)).im = b := by simp
    rw [Complex.normSq_apply, hRe, hIm']
    ring
  have hIntegrand (a : ℝ) :
      -(1 / Real.pi) *
        (((1 / (k : ℝ) : ℂ) * ∑ i : Fin n, (((a : ℂ) + (b : ℂ) * Complex.I) - (x i : ℂ))⁻¹).im) =
      (1 / (k : ℝ)) * ((1 / Real.pi) * ∑ i : Fin n, b / ((a - x i) ^ 2 + b ^ 2)) := by
    have hCast : (1 / (k : ℝ) : ℂ) = ((1 / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hCast, Complex.im_ofReal_mul, Complex.im_sum]
    have hSum : (∑ i : Fin n, ((((a : ℂ) + (b : ℂ) * Complex.I) - (x i : ℂ))⁻¹).im) =
        -∑ i : Fin n, b / ((a - x i) ^ 2 + b ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linarith [hIm a (x i)]
    rw [hSum]; ring
  simp_rw [hIntegrand]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_poisson_eq_arctan_sub hb u v (x i)
  · intro i _
    exact (continuous_poisson_density hb (x i)).intervalIntegrable u v

/-- Direct `L¹` Stieltjes-imaginary-part criterion for `TallTailApprox`:
if `∫ a in (-(R + η))..(R + 1 + η), |-(1/π) Im m_x(a + i b) - ρ(a)| ≤ δ_st`,
then `TallTailApprox η (tallEmpiricalTail k x) (fun z => ∫ t in Ici z, ρ t)`. -/
theorem tallTailApprox_of_stieltjes_im_L1_close {n k : ℕ} (hk : 0 < k)
    {x : Fin n → ℝ} {ρ : ℝ → ℝ} {R b η δ_st : ℝ}
    (hR : 0 ≤ R) (hb : 0 < b) (hη : 0 < η)
    (hxBnd : ∀ i : Fin n, |x i| ≤ R)
    (hρNN : ∀ t, 0 ≤ ρ t) (hρInt : Integrable ρ volume)
    (hρSupp : ∀ t, R < |t| → ρ t = 0)
    (hMass : (∫ t, ρ t) = (n : ℝ) / (k : ℝ))
    (hL1 : (∫ a in (-(R + η))..(R + 1 + η),
      |-(1 / Real.pi) *
        (((1 / (k : ℝ) : ℂ) * ∑ i : Fin n, (((a : ℂ) + (b : ℂ) * Complex.I) - (x i : ℂ))⁻¹).im) -
        ρ a|) ≤ δ_st)
    (hTol : δ_st + 2 * ((n : ℝ) / (k : ℝ)) * b / (Real.pi * η) ≤ η) :
    TallTailApprox η (tallEmpiricalTail k x) (fun z => ∫ t in Ici z, ρ t) := by
  let f : ℝ → ℝ := fun a =>
    -(1 / Real.pi) *
      (((1 / (k : ℝ) : ℂ) * ∑ i : Fin n, (((a : ℂ) + (b : ℂ) * Complex.I) - (x i : ℂ))⁻¹).im)
  have hfCont : Continuous f := by
    dsimp only [f]
    refine continuous_const.mul (Complex.continuous_im.comp (continuous_const.mul ?_))
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.inv₀ ?_ fun a h => ?_
    · exact ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
    · have := congrArg Complex.im h; simp at this; linarith
  refine tallTailApprox_of_stieltjes_L1_close hk hR hb hη hxBnd hρNN hρInt hρSupp hMass ?_ hTol
  intro u hu
  let V : ℝ := R + 1 + η
  have huV : u ≤ V := by dsimp only [V]; linarith [hu.2]
  have hA : -(R + η) ≤ u := hu.1
  rw [← stieltjes_im_integral_eq_sum_arctanWindow hb u V x,
    ← intervalIntegral.integral_sub (hfCont.intervalIntegrable u V) (hρInt.intervalIntegrable)]
  calc |∫ a in u..V, (f a - ρ a)|
      ≤ ∫ a in u..V, |f a - ρ a| :=
        intervalIntegral.abs_integral_le_integral_abs huV
    _ ≤ ∫ a in (-(R + η))..V, |f a - ρ a| := by
        have hIntAll : IntervalIntegrable (fun a => |f a - ρ a|) volume (-(R + η)) V :=
          ((hfCont.intervalIntegrable _ _).sub hρInt.intervalIntegrable).abs
        have hInt1 : IntervalIntegrable (fun a => |f a - ρ a|) volume (-(R + η)) u :=
          ((hfCont.intervalIntegrable _ _).sub hρInt.intervalIntegrable).abs
        have hInt2 : IntervalIntegrable (fun a => |f a - ρ a|) volume u V :=
          ((hfCont.intervalIntegrable _ _).sub hρInt.intervalIntegrable).abs
        have hAdd := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
        have hNN : 0 ≤ ∫ a in (-(R + η))..u, |f a - ρ a| :=
          intervalIntegral.integral_nonneg hA fun _ _ => abs_nonneg _
        linarith only [hAdd, hNN]
    _ ≤ δ_st := hL1

/-- **1D `W₁` Identity and Tail-to-Quantile Bound (`l1_monotone_le_of_tallTailApprox`)**:
for any two monotone vectors `x, y : Fin n → ℝ` bounded by `[-R, R]` (`R ≥ 0`) satisfying
`TallTailApprox η (tallEmpiricalTail k x) (tallEmpiricalTail k y)` (`η ≥ 0`),
`(1 / k) * ∑ i : Fin n, |x i - y i| ≤ 2 * ((n : ℝ) / k + R) * η`. -/
theorem l1_monotone_le_of_tallTailApprox {n k : ℕ} (hk : 0 < k)
    {x y : Fin n → ℝ} {R η : ℝ} (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hxM : Monotone x) (hyM : Monotone y)
    (hxB : ∀ i : Fin n, |x i| ≤ R) (hyB : ∀ i : Fin n, |y i| ≤ R)
    (hApp : TallTailApprox η (tallEmpiricalTail k x) (tallEmpiricalTail k y)) :
    (1 / (k : ℝ)) * (∑ i : Fin n, |x i - y i|) ≤ 2 * ((n : ℝ) / (k : ℝ) + R) * η := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- Step 1: `|a - b| = ∫ t in (-R)..R, |(if t ≤ a then 1 else 0) - (if t ≤ b then 1 else 0)|`
  have hAbsInt (a b : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
      |a - b| = ∫ t in (-R)..R, |(if t ≤ a then (1 : ℝ) else 0) - (if t ≤ b then (1 : ℝ) else 0)| := by
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm, this b a hb ha (le_of_not_ge hab)]
      exact intervalIntegral.integral_congr fun t _ => abs_sub_comm _ _
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    have hEq : (fun t : ℝ => |(if t ≤ a then (1 : ℝ) else 0) - (if t ≤ b then (1 : ℝ) else 0)|) =
        (Ioc a b).indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases hta : t ≤ a
      · have htb : t ≤ b := hta.trans hab
        have hNot : t ∉ Ioc a b := fun h => not_lt_of_ge hta h.1
        rw [if_pos hta, if_pos htb, sub_self, abs_zero, Set.indicator_of_notMem hNot]
      · by_cases htb : t ≤ b
        · have hMem : t ∈ Ioc a b := ⟨lt_of_not_ge hta, htb⟩
          rw [if_neg hta, if_pos htb, zero_sub, abs_neg, abs_one, Set.indicator_of_mem hMem]
        · have hNot : t ∉ Ioc a b := fun h => htb h.2
          rw [if_neg hta, if_neg htb, sub_self, abs_zero, Set.indicator_of_notMem hNot]
    rw [hEq, intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
    have hInter : Ioc (-R) R ∩ Ioc a b = Ioc a b :=
      Set.inter_eq_right.mpr fun t ht => ⟨lt_of_le_of_lt ha'.1 ht.1, ht.2.trans hb'.2⟩
    rw [hInter, Real.volume_real_Ioc_of_le hab]
  -- Step 2: Same-sign cancellation across `i : Fin n` for monotone `x, y`
  have hSameSign (t : ℝ) :
      (∑ i : Fin n, |(if t ≤ x i then (1 : ℝ) else 0) - (if t ≤ y i then (1 : ℝ) else 0)|) =
      |(∑ i : Fin n, (if t ≤ x i then (1 : ℝ) else 0)) - (∑ i : Fin n, (if t ≤ y i then (1 : ℝ) else 0))| := by
    rw [← Finset.sum_sub_distrib]
    by_cases hAll : ∀ i : Fin n, t ≤ y i → t ≤ x i
    · have hNN (i : Fin n) : 0 ≤ (if t ≤ x i then (1 : ℝ) else 0) - (if t ≤ y i then (1 : ℝ) else 0) := by
        by_cases hy : t ≤ y i
        · rw [if_pos (hAll i hy), if_pos hy, sub_self]
        · rw [if_neg hy, sub_zero]; split_ifs <;> norm_num
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hNN i)]
      exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hNN i)
    · push_neg at hAll
      obtain ⟨i₀, hy₀, hx₀⟩ := hAll
      have hRev : ∀ i : Fin n, t ≤ x i → t ≤ y i := fun i hxi => by
        have hlt : i₀ < i := by
          by_contra! hle
          exact not_le_of_gt hx₀ (hxi.trans (hxM hle))
        exact hy₀.trans (hyM hlt.le)
      have hNP (i : Fin n) : (if t ≤ x i then (1 : ℝ) else 0) - (if t ≤ y i then (1 : ℝ) else 0) ≤ 0 := by
        by_cases hx : t ≤ x i
        · rw [if_pos hx, if_pos (hRev i hx), sub_self]
        · rw [if_neg hx, zero_sub]; split_ifs <;> norm_num
      rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => hNP i), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => abs_of_nonpos (hNP i)
  have hTailEq (v : Fin n → ℝ) (t : ℝ) :
      tallEmpiricalTail k v t = (1 / (k : ℝ)) * ∑ i : Fin n, if t ≤ v i then (1 : ℝ) else 0 := by
    unfold tallEmpiricalTail
    rw [one_div, inv_mul_eq_div, Finset.sum_boole]
  have hIntInd (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ => |(if t ≤ a then (1 : ℝ) else 0) - (if t ≤ b then (1 : ℝ) else 0)|)
        volume (-R) R := by
    have h1 : IntervalIntegrable (fun t : ℝ => if t ≤ a then (1 : ℝ) else 0) volume (-R) R :=
      (Antitone.intervalIntegrable fun u v huv => by
        by_cases hv : v ≤ a
        · rw [if_pos hv, if_pos (huv.trans hv)]
        · rw [if_neg hv]; split_ifs <;> norm_num)
    have h2 : IntervalIntegrable (fun t : ℝ => if t ≤ b then (1 : ℝ) else 0) volume (-R) R :=
      (Antitone.intervalIntegrable fun u v huv => by
        by_cases hv : v ≤ b
        · rw [if_pos hv, if_pos (huv.trans hv)]
        · rw [if_neg hv]; split_ifs <;> norm_num)
    exact (h1.sub h2).abs
  have hW1 : (1 / (k : ℝ)) * (∑ i : Fin n, |x i - y i|) =
      ∫ t in (-R)..R, |tallEmpiricalTail k x t - tallEmpiricalTail k y t| := by
    simp_rw [fun i => hAbsInt (x i) (y i) (hxB i) (hyB i)]
    rw [← intervalIntegral.integral_finsetSum fun i _ => hIntInd (x i) (y i),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hSameSign t, hTailEq x t, hTailEq y t, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hkR)]
  -- Step 3: Bound `|tail_x t - tail_y t| ≤ (tail_y (t - η) - tail_y (t + η)) + η` and telescope!
  have hTyAnti : Antitone (tallEmpiricalTail k y) := fun u v huv => by
    rw [hTailEq y u, hTailEq y v]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    by_cases hv : v ≤ y i
    · rw [if_pos hv, if_pos (huv.trans hv)]
    · rw [if_neg hv]; split_ifs <;> norm_num
  have hTyBnd (t : ℝ) : 0 ≤ tallEmpiricalTail k y t ∧ tallEmpiricalTail k y t ≤ (n : ℝ) / (k : ℝ) := by
    rw [hTailEq y t]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)
    · calc (1 / (k : ℝ)) * ∑ i : Fin n, (if t ≤ y i then (1 : ℝ) else 0)
          ≤ (1 / (k : ℝ)) * ∑ _ : Fin n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num) (by positivity)
        _ = (n : ℝ) / (k : ℝ) := by simp [one_div, inv_mul_eq_div]
  have hPt (t : ℝ) :
      |tallEmpiricalTail k x t - tallEmpiricalTail k y t| ≤
        (tallEmpiricalTail k y (t - η) - tallEmpiricalTail k y (t + η)) + η := by
    obtain ⟨hL, hU⟩ := hApp t
    have hM1 : tallEmpiricalTail k y t ≤ tallEmpiricalTail k y (t - η) := hTyAnti (by linarith)
    have hM2 : tallEmpiricalTail k y (t + η) ≤ tallEmpiricalTail k y t := hTyAnti (by linarith)
    rw [abs_le]
    exact ⟨by linarith only [hL, hM1], by linarith only [hU, hM2]⟩
  have hIntDiff : IntervalIntegrable (fun t => |tallEmpiricalTail k x t - tallEmpiricalTail k y t|) volume (-R) R :=
    ((Antitone.intervalIntegrable fun u v huv => by
      rw [hTailEq x u, hTailEq x v]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      by_cases hv : v ≤ x i
      · rw [if_pos hv, if_pos (huv.trans hv)]
      · rw [if_neg hv]; split_ifs <;> norm_num).sub (hTyAnti.intervalIntegrable)).abs
  have hIntShiftL : IntervalIntegrable (fun t => tallEmpiricalTail k y (t - η)) volume (-R) R :=
    (Antitone.intervalIntegrable fun u v huv => hTyAnti (by linarith))
  have hIntShiftR : IntervalIntegrable (fun t => tallEmpiricalTail k y (t + η)) volume (-R) R :=
    (Antitone.intervalIntegrable fun u v huv => hTyAnti (by linarith))
  rw [hW1]
  have hStep := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) hIntDiff
    ((hIntShiftL.sub hIntShiftR).add intervalIntegrable_const) (fun t _ => hPt t)
  refine hStep.trans ?_
  rw [intervalIntegral.integral_add (hIntShiftL.sub hIntShiftR) intervalIntegrable_const,
    intervalIntegral.integral_sub hIntShiftL hIntShiftR,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_sub_right (tallEmpiricalTail k y) η,
    intervalIntegral.integral_comp_add_right (tallEmpiricalTail k y) η]
  -- Telescope `∫_{-R-η}^{R-η} - ∫_{-R+η}^{R+η} = ∫_{-R-η}^{-R+η} - ∫_{R-η}^{R+η} ≤ 2 η M`
  have hTele : (∫ t in (-R - η)..(R - η), tallEmpiricalTail k y t) -
      (∫ t in (-R + η)..(R + η), tallEmpiricalTail k y t) =
      (∫ t in (-R - η)..(-R + η), tallEmpiricalTail k y t) -
      (∫ t in (R - η)..(R + η), tallEmpiricalTail k y t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hTyAnti.intervalIntegrable (μ := volume) (a := -R - η) (b := -R + η))
      (hTyAnti.intervalIntegrable (μ := volume) (a := -R + η) (b := R - η))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hTyAnti.intervalIntegrable (μ := volume) (a := -R + η) (b := R - η))
      (hTyAnti.intervalIntegrable (μ := volume) (a := R - η) (b := R + η))
    linarith only [h1, h2]
  rw [hTele]
  have hPos1 : (∫ t in (-R - η)..(-R + η), tallEmpiricalTail k y t) ≤ 2 * η * ((n : ℝ) / (k : ℝ)) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : -R - η ≤ -R + η)
      (hTyAnti.intervalIntegrable (μ := volume)) intervalIntegrable_const (fun t _ => (hTyBnd t).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith only [h1]
  have hNonneg2 : 0 ≤ ∫ t in (R - η)..(R + η), tallEmpiricalTail k y t :=
    intervalIntegral.integral_nonneg (by linarith : R - η ≤ R + η) fun t _ => (hTyBnd t).1
  linarith only [hPos1, hNonneg2]

end StieltjesInversion

end

end AggarwalHuang
