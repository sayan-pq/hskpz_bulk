module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Row transfer matrices for multipath partition functions -/

public section

namespace HalfSpaceKPZ.Polymer

/-- A path crosses one row along an interval, including both its entry and
exit vertices. A move to the left is inadmissible. -/
@[expose] def stripRowTransfer {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b ↦ if a ≤ b then ∏ i ∈ Finset.Icc a b, w i else 0

/-- Concatenation of rows multiplies their transfer matrices in row order. -/
@[expose] def stripTransfer {n : ℕ} (rows : List (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  (rows.map stripRowTransfer).prod

theorem stripTransfer_append {n : ℕ} (L M : List (Fin n → ℝ)) :
    stripTransfer (L ++ M) = stripTransfer L * stripTransfer M := by
  simp only [stripTransfer, List.map_append, List.prod_append]

/-- Adding a column to a horizontal segment appends its vertex weight. The
Kronecker entry accounts for entering the row at that column. -/
theorem stripRowTransfer_column_succ {n : ℕ} (w : Fin (n + 1) → ℝ)
    (a : Fin (n + 1)) (j : Fin n) :
    stripRowTransfer w a j.succ =
      w j.succ * ((if a = j.succ then 1 else 0) + stripRowTransfer w a j.castSucc) := by
  have hlt : j.castSucc < j.succ := Fin.castSucc_lt_succ
  have hjump : j.succ.val = j.castSucc.val + 1 := rfl
  by_cases ha : a ≤ j.castSucc
  · have hn : a ≠ j.succ := fun h ↦ (not_le_of_gt hlt) (h ▸ ha)
    have hi : Finset.Icc a j.succ = insert j.succ (Finset.Icc a j.castSucc) := by
      ext p
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨hap, hpj⟩
        by_cases he : p = j.succ
        · exact Or.inl he
        · exact Or.inr ⟨hap, by omega⟩
      · rintro (rfl | ⟨hp, hq⟩)
        · exact ⟨ha.trans hlt.le, le_rfl⟩
        · exact ⟨hp, hq.trans hlt.le⟩
    have hm : j.succ ∉ Finset.Icc a j.castSucc :=
      fun h ↦ (not_le_of_gt hlt) (Finset.mem_Icc.mp h).2
    rw [stripRowTransfer, stripRowTransfer, ite_eq_left (ha.trans hlt.le), ite_eq_left ha,
      ite_eq_right hn, zero_add, hi, Finset.prod_insert hm]
  · by_cases hn : a = j.succ
    · subst a
      simp [stripRowTransfer, not_le_of_gt hlt]
    · have h : ¬ a ≤ j.succ := by omega
      simp [stripRowTransfer, ha, hn, h]

theorem stripRowTransfer_column_zero {n : ℕ} (w : Fin (n + 1) → ℝ) (a : Fin (n + 1)) :
    stripRowTransfer w a 0 = if a = 0 then w 0 else 0 := by
  by_cases h : a = 0
  · subst a
    simp [stripRowTransfer]
  · simp [stripRowTransfer, h]

/-- The column equation for a transfer matrix after adding its final row. -/
theorem stripTransfer_append_column_succ {n : ℕ} (rows : List (Fin (n + 1) → ℝ))
    (w : Fin (n + 1) → ℝ) (a : Fin (n + 1)) (j : Fin n) :
    stripTransfer (rows ++ [w]) a j.succ =
      w j.succ * (stripTransfer rows a j.succ + stripTransfer (rows ++ [w]) a j.castSucc) := by
  have hw : stripTransfer [w] = stripRowTransfer w := by simp [stripTransfer]
  rw [stripTransfer_append, hw]
  simp only [Matrix.mul_apply]
  calc
    _ = ∑ c : Fin (n + 1), w j.succ * (stripTransfer rows a c *
        ((if c = j.succ then 1 else 0) + stripRowTransfer w c j.castSucc)) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [stripRowTransfer_column_succ]
      exact mul_left_comm _ _ _
    _ = _ := by
      simp only [← Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem stripTransfer_append_column_zero {n : ℕ} (rows : List (Fin (n + 1) → ℝ))
    (w : Fin (n + 1) → ℝ) (a : Fin (n + 1)) :
    stripTransfer (rows ++ [w]) a 0 = w 0 * stripTransfer rows a 0 := by
  have hw : stripTransfer [w] = stripRowTransfer w := by simp [stripTransfer]
  rw [stripTransfer_append, hw, Matrix.mul_apply]
  simp_rw [stripRowTransfer_column_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]
  exact mul_comm _ _

/-- The columns of the strip path at entry, between successive rows, and at
exit determine all its horizontal segments. -/
abbrev StripPath (n m : ℕ) := Fin (m + 1) → Fin n

/-- The inclusive row products assign a factor to every vertex visited, once
per vertex. An attempted backward segment makes the weight zero. -/
@[expose] def stripPathWeight {n : ℕ} (rows : List (Fin n → ℝ))
    (v : StripPath n rows.length) : ℝ :=
  ∏ i : Fin rows.length, stripRowTransfer rows[i] (v i.castSucc) (v i.succ)

private theorem stripPathWeight_cons {n : ℕ} (w : Fin n → ℝ) (rows : List (Fin n → ℝ))
    (v : StripPath n (rows.length + 1)) :
    stripPathWeight (w :: rows) v =
      stripRowTransfer w (v 0) (v (0 : Fin (rows.length + 1)).succ) *
        stripPathWeight rows (v ∘ Fin.succ) := by
  change (∏ i : Fin (rows.length + 1), stripRowTransfer ((w :: rows)[i]) (v i.castSucc) (v i.succ)) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, stripPathWeight, Function.comp_apply]
  rfl

/-- The transfer-matrix entry equals the finite sum over the lattice paths
encoded by their column at each vertical transition. -/
theorem stripTransfer_apply_eq_sum_paths {n : ℕ} (rows : List (Fin n → ℝ)) (a b : Fin n) :
    stripTransfer rows a b =
      ∑ v : StripPath n rows.length,
        if v 0 = a ∧ v (Fin.last rows.length) = b then stripPathWeight rows v else 0 := by
  classical
  induction rows generalizing a with
  | nil =>
    rw [stripTransfer, List.map_nil, List.prod_nil, Matrix.one_apply]
    let e : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
    change _ = ∑ v : Fin 1 → Fin n, if v 0 = a ∧ v (Fin.last 0) = b then stripPathWeight [] v else 0
    rw [← e.symm.sum_comp]
    have hv (i : Fin n) (j : Fin 1) : e.symm i j = i := rfl
    simp only [hv, stripPathWeight, List.length_nil, Fin.prod_univ_zero]
    rw [Finset.sum_congr rfl (g := fun i ↦ if i = a then (if a = b then (1 : ℝ) else 0) else 0)
      (fun i _ ↦ by by_cases h : i = a <;> simp [h]), Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]
  | cons w rows ih =>
    rw [stripTransfer, List.map_cons, List.prod_cons, Matrix.mul_apply]
    change (∑ c : Fin n, stripRowTransfer w a c * stripTransfer rows c b) = _
    simp_rw [ih]
    let e := Fin.consEquiv (fun _ : Fin (rows.length + 2) ↦ Fin n)
    change _ = ∑ v : Fin (rows.length + 2) → Fin n,
      if v 0 = a ∧ v (Fin.last (rows.length + 1)) = b then stripPathWeight (w :: rows) v else 0
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, Fin.cons_zero, stripPathWeight_cons,
      Function.comp_def, Fin.cons_succ, ← Fin.succ_last]
    rw [Finset.sum_comm]
    have hsum (v : StripPath n rows.length) :
        (∑ c : Fin n, stripRowTransfer w a c *
          (if v 0 = c ∧ v (Fin.last rows.length) = b then stripPathWeight rows v else 0)) =
        if v (Fin.last rows.length) = b then stripRowTransfer w a (v 0) * stripPathWeight rows v else 0 := by
      by_cases hv : v (Fin.last rows.length) = b
      · simp only [hv, and_true, ite_true, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      · simp [hv]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hsum]
    have hv (c : Fin n) :
        (if c = a ∧ v (Fin.last rows.length) = b then
          stripRowTransfer w c (v 0) * stripPathWeight rows (fun i ↦ v i) else 0) =
        if c = a then
          (if v (Fin.last rows.length) = b then stripRowTransfer w a (v 0) * stripPathWeight rows v else 0)
        else 0 := by
      by_cases h : c = a <;> simp_all
    simp_rw [hv]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- A strip-path family is disjoint if the closed intervals occupied on each
row by its distinct paths are disjoint. -/
@[expose] def stripPathFamilyDisjoint {k n m : ℕ} (P : Fin k → StripPath n m) : Prop :=
  ∀ i j, i ≠ j → ∀ r : Fin m,
    Disjoint (Finset.Icc (P i r.castSucc) (P i r.succ))
      (Finset.Icc (P j r.castSucc) (P j r.succ))

instance {k n m : ℕ} : DecidablePred (stripPathFamilyDisjoint (k := k) (n := n) (m := m)) := by
  intro P
  unfold stripPathFamilyDisjoint
  infer_instance

/-- The transfer minor expands as the alternating sum over endpoint matchings
and the corresponding tuples of strip paths. -/
theorem det_stripTransfer_eq_signed_path_families {n k : ℕ} (rows : List (Fin n → ℝ))
    (a b : Fin k → Fin n) :
    ((stripTransfer rows).submatrix a b).det =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) *
        ∑ P : Fin k → StripPath n rows.length,
          ∏ i : Fin k, if P i 0 = a (σ i) ∧ P i (Fin.last rows.length) = b i then
            stripPathWeight rows (P i) else 0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.submatrix_apply, Units.smul_def,
    zsmul_eq_mul, stripTransfer_apply_eq_sum_paths]
  rw [Fintype.prod_sum]

end HalfSpaceKPZ.Polymer
