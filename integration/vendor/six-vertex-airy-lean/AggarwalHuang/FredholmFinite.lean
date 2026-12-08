import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Finite determinant expansions and concentration

The two estimates here are the determinant expansion by principal minors
and the centered exponential bound for a Hermitian contraction.
-/

namespace AggarwalHuang

open Matrix
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expansion of (det(I+vM)) by principal submatrices. -/
theorem det_one_add_smul_eq_principalMinors (M : Matrix ι ι ℝ) (v : ℝ) :
    (1 + v • M).det = ∑ s : Finset ι,
      v ^ s.card * (M.submatrix (fun i : s => (i : ι)) (fun j : s => (j : ι))).det := by
  let D := (Matrix.detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap
  have h := D.map_add_univ (v • M).row (1 : Matrix ι ι ℝ).row
  change (v • M + 1).det = ∑ s : Finset ι,
    Matrix.det (Matrix.of (s.piecewise (v • M).row (1 : Matrix ι ι ℝ).row)) at h
  rw [add_comm, h]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.det_piecewise_one_eq_submatrix_det]
  change (v • M.submatrix (fun i : s => (i : ι)) (fun j : s => (j : ι))).det = _
  rw [Matrix.det_smul, Fintype.card_coe]

private def injectiveTupleRange {n : ℕ} (f : {f : Fin n → ι // Function.Injective f}) : Finset ι :=
  Finset.univ.image f.1

private def injectiveTupleFiberEquiv (n : ℕ) (s : Finset ι) :
    {f : {f : Fin n → ι // Function.Injective f} // injectiveTupleRange f = s} ≃
      (Fin n ≃ s) where
  toFun := fun f => Equiv.ofBijective
    (fun i => ⟨f.1.1 i, by
      have hmem : f.1.1 i ∈ injectiveTupleRange f.1 :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact Eq.mp (congrArg (fun t : Finset ι => f.1.1 i ∈ t) f.2) hmem⟩) (by
      constructor
      · intro i j h
        exact f.1.2 (congrArg Subtype.val h)
      · intro j
        have hj : (j : ι) ∈ injectiveTupleRange f.1 :=
          Eq.mpr (congrArg (fun t : Finset ι => (j : ι) ∈ t) f.2) j.2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
        exact ⟨i, Subtype.ext hi⟩)
  invFun := fun e => ⟨⟨fun i => (e i).1, Subtype.val_injective.comp e.injective⟩, by
    ext j
    constructor
    · intro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact (e i).2
    · intro hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩⟩
  left_inv := fun f => Subtype.ext (Subtype.ext (funext fun _ => rfl))
  right_inv := fun e => Equiv.ext fun _ => rfl

private theorem count_injectiveTuples_with_range (n : ℕ) (s : Finset ι) (hs : s.card = n) :
    (Finset.univ.filter fun f : {f : Fin n → ι // Function.Injective f} =>
      injectiveTupleRange f = s).card = n.factorial := by
  classical
  let e : Fin n ≃ s := Fintype.equivOfCardEq (by simp [hs])
  rw [← Fintype.card_subtype, Fintype.card_congr (injectiveTupleFiberEquiv n s),
    Fintype.card_equiv e, Fintype.card_fin]

private theorem sum_tuple_submatrix_det (n : ℕ) (M : Matrix ι ι ℝ) :
    (∑ f : Fin n → ι, (M.submatrix f f).det) =
      (n.factorial : ℝ) * ∑ s ∈ (Finset.univ : Finset ι).powersetCard n,
        (M.submatrix (fun i : s => (i : ι)) (fun j : s => (j : ι))).det := by
  classical
  let d (f : Fin n → ι) := (M.submatrix f f).det
  have hZ (f : Fin n → ι) (hf : ¬ Function.Injective f) : d f = 0 := by
    obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.mp hf
    exact Matrix.det_zero_of_row_eq hij (funext fun k => congrArg (fun a => M a (f k)) h)
  have hInj : (∑ f : Fin n → ι, d f) = ∑ f : {f : Fin n → ι // Function.Injective f}, d f.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter Function.Injective) (by simp) d, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : Function.Injective f
    · rw [if_pos h]
    · rw [if_neg h, hZ f h]
  let S := (Finset.univ : Finset ι).powersetCard n
  have hMaps (f : {f : Fin n → ι // Function.Injective f})
      (_ : f ∈ Finset.univ) : injectiveTupleRange f ∈ S := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ f.2).trans (by simp)⟩
  rw [hInj, ← Finset.sum_fiberwise_of_maps_to hMaps (fun f => d f.1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : s.card = n := (Finset.mem_powersetCard.mp hs).2
  let A := M.submatrix (fun i : s => (i : ι)) (fun j : s => (j : ι))
  have hEq (f : {f : Fin n → ι // Function.Injective f})
      (hf : f ∈ Finset.univ.filter fun g => injectiveTupleRange g = s) : d f.1 = A.det := by
    let e := injectiveTupleFiberEquiv n s ⟨f, (Finset.mem_filter.mp hf).2⟩
    exact Matrix.det_submatrix_equiv_self e A
  change (∑ f ∈ Finset.univ with injectiveTupleRange f = s, d f.1) = (n.factorial : ℝ) * A.det
  rw [Finset.sum_congr rfl hEq, Finset.sum_const, count_injectiveTuples_with_range n s hs',
    nsmul_eq_mul]

/-- A finite determinant as a sum over all ordered tuples of its submatrix determinants. -/
theorem det_one_add_smul_eq_tupleDeterminants (M : Matrix ι ι ℝ) (v : ℝ) :
    (1 + v • M).det =
      ∑ n ∈ Finset.range (Fintype.card ι + 1), (v ^ n / (n.factorial : ℝ)) *
        ∑ f : Fin n → ι, (M.submatrix f f).det := by
  classical
  rw [det_one_add_smul_eq_principalMinors]
  have hMaps (s : Finset ι) (_ : s ∈ Finset.univ) :
      s.card ∈ Finset.range (Fintype.card ι + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  apply Finset.sum_congr rfl
  intro n _
  have hS : (Finset.univ.filter fun s : Finset ι => s.card = n) =
      (Finset.univ : Finset ι).powersetCard n := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [hS, sum_tuple_submatrix_det]
  have h : (∑ s ∈ (Finset.univ : Finset ι).powersetCard n,
      v ^ s.card * (M.submatrix (fun i : s => (i : ι)) (fun j : s => (j : ι))).det) =
        v ^ n * ∑ s ∈ (Finset.univ : Finset ι).powersetCard n,
          (M.submatrix (fun i : s => (i : ι)) (fun j : s => (j : ι))).det := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [(Finset.mem_powersetCard.mp hs).2]
  rw [h]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

private theorem exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  linarith only [(le_abs_self (Real.exp x - 1 - x)).trans (Real.abs_exp_sub_one_sub_id_le hx)]

theorem bernoulli_centered_exp_bound {p θ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hθ : |θ| ≤ 1) :
    Real.exp (-θ * p) * (1 + (Real.exp θ - 1) * p) ≤ Real.exp (θ ^ 2 * (p * (1 - p))) := by
  have hq : 0 ≤ 1 - p := by linarith
  have habs (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) : |θ * v| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_right hθ hv).trans (by simpa using hv')
  have h₀ : Real.exp (-θ * p) ≤ 1 + (-θ * p) + (-θ * p) ^ 2 := by
    apply exp_le_one_add_add_sq
    simpa only [neg_mul, abs_neg] using habs p hp hp'
  have h₁ : Real.exp (θ * (1 - p)) ≤ 1 + θ * (1 - p) + (θ * (1 - p)) ^ 2 :=
    exp_le_one_add_add_sq (habs (1 - p) hq (by linarith))
  have hL : Real.exp (-θ * p) * (1 + (Real.exp θ - 1) * p) =
      (1 - p) * Real.exp (-θ * p) + p * Real.exp (θ * (1 - p)) := by
    rw [show θ * (1 - p) = -θ * p + θ by ring, Real.exp_add]
    ring
  rw [hL]
  calc
    _ ≤ (1 - p) * (1 + (-θ * p) + (-θ * p) ^ 2) +
        p * (1 + θ * (1 - p) + (θ * (1 - p)) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ hq) (mul_le_mul_of_nonneg_left h₁ hp)
    _ = 1 + θ ^ 2 * (p * (1 - p)) := by ring
    _ ≤ _ := Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _)

private theorem eigenvalues_le_one_of_posSemidef_sub {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (hI : (1 - M).PosSemidef) (i : ι) :
    hM.eigenvalues i ≤ 1 := by
  let w : ι → ℝ := hM.eigenvectorBasis i
  have hwNe : w ≠ 0 := by
    intro h
    exact hM.eigenvectorBasis.orthonormal.ne_zero i (by simpa [w] using h)
  have hw : 0 < star w ⬝ᵥ w := by
    have hNZ : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact hwNe (funext h)
    obtain ⟨j, hj⟩ := hNZ
    rw [show star w = w by ext a; rfl]
    exact (mul_self_pos.mpr hj).trans_le
      (Finset.single_le_sum (fun k _ => mul_self_nonneg (w k)) (Finset.mem_univ j))
  have hV : (1 - M) *ᵥ w = (1 - hM.eigenvalues i) • w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, show M *ᵥ w = hM.eigenvalues i • w from
      hM.mulVec_eigenvectorBasis i, sub_smul, one_smul]
  have hn := hI.dotProduct_mulVec_nonneg w
  rw [hV, dotProduct_smul] at hn
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hw).mp hn)

private theorem unitary_matrix_det_trace (U : Matrix.unitaryGroup ι ℝ) (d : ι → ℝ) :
    (((U : Matrix ι ι ℝ) * diagonal d * star (U : Matrix ι ι ℝ)).det =
      ∏ i, d i) ∧
      ((U : Matrix ι ι ℝ) * diagonal d * star (U : Matrix ι ι ℝ)).trace = ∑ i, d i := by
  have hu := (Matrix.mem_unitaryGroup_iff.mp U.2)
  have hu' := (Matrix.mem_unitaryGroup_iff'.mp U.2)
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hu, Matrix.det_one,
      one_mul, Matrix.det_diagonal]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu', one_mul, Matrix.trace_diagonal]

/-- The standardized Bernoulli exponential bound after diagonalizing a finite
positive contraction. -/
theorem centered_det_exp_bound (M : Matrix ι ι ℝ) (hM : M.PosSemidef) (hI : (1 - M).PosSemidef)
    (θ : ℝ) (hθ : |θ| ≤ 1) :
    Real.exp (-θ * M.trace) * (1 + (Real.exp θ - 1) • M).det ≤
      Real.exp (θ ^ 2 * (M.trace - (M * M).trace)) := by
  let hH := hM.isHermitian
  let p := hH.eigenvalues
  let U := hH.eigenvectorUnitary
  have hP (i : ι) : 0 ≤ p i ∧ p i ≤ 1 :=
    ⟨hM.eigenvalues_nonneg i, eigenvalues_le_one_of_posSemidef_sub hH hI i⟩
  let V : Matrix ι ι ℝ := U
  have hU : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU' : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hSpec : M = V * diagonal p * star V := hH.spectral_theorem
  have hTr : M.trace = ∑ i, p i := hSpec ▸ (unitary_matrix_det_trace U p).2
  have hSq : M * M = V * diagonal (fun i => p i ^ 2) * star V := by
    calc
      _ = (V * diagonal p * star V) * (V * diagonal p * star V) := congrArg₂ (· * ·) hSpec hSpec
      _ = V * (diagonal p * ((star V * V) * diagonal p)) * star V := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hU', one_mul, Matrix.diagonal_mul_diagonal]
        simp only [pow_two]
  have hTrSq : (M * M).trace = ∑ i, p i ^ 2 :=
    congrArg Matrix.trace hSq |>.trans (unitary_matrix_det_trace U (fun i => p i ^ 2)).2
  let v := Real.exp θ - 1
  have hDiag : 1 + v • M = V * diagonal (fun i => 1 + v * p i) * star V := by
    have hD : diagonal (fun i => 1 + v * p i) = (1 : Matrix ι ι ℝ) + v • diagonal p := by
      rw [← Matrix.diagonal_one', ← Matrix.diagonal_smul]
      exact (Matrix.diagonal_add (1 : ι → ℝ) (v • p)).symm
    rw [hD, Matrix.mul_add, Matrix.add_mul,
      mul_one, hU, Matrix.mul_smul, Matrix.smul_mul, ← hSpec]
  have hDet : (1 + v • M).det = ∏ i, (1 + v * p i) :=
    congrArg Matrix.det hDiag |>.trans (unitary_matrix_det_trace U (fun i => 1 + v * p i)).1
  have hVar : M.trace - (M * M).trace = ∑ i, p i * (1 - p i) := by
    rw [hTr, hTrSq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  change Real.exp (-θ * M.trace) * (1 + v • M).det ≤ _
  rw [hVar, hTr, hDet, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    have h := hP i
    have hS : 1 + v * p i = (1 - p i) + Real.exp θ * p i := by unfold v; ring
    rw [hS]
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg (sub_nonneg.mpr h.2)
      (mul_nonneg (Real.exp_nonneg _) h.1))
  · intro i _
    exact bernoulli_centered_exp_bound (hP i).1 (hP i).2 hθ

end

end AggarwalHuang
