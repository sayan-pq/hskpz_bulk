module

public import HalfSpaceKPZ.Polymer.GeometricRSKType
public import HalfSpaceKPZ.Polymer.GeometricRSKSymmetricVolume
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Recovering the vertical transfer matrix from the bottom gRSK pattern -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The flag minor of order `k` in the prefix of width `j` of a square matrix. -/
@[expose] def matrixFlagData {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k j : Fin (n + 1)) : ℝ :=
  if h : k.val ≤ j.val then
    (A.submatrix (fun i : Fin k.val ↦ ⟨i.val, by omega⟩)
      (fun i : Fin k.val ↦ ⟨j.val - k.val + i.val, by omega⟩)).det
  else 0

theorem matrixFlagData_stripTransfer {n : ℕ} (rows : List (Fin n → ℝ))
    (k j : Fin (n + 1)) :
    matrixFlagData (stripTransfer rows) k j = stripFlagMinor rows k.val j.val := by
  have hj : j.val ≤ n := by omega
  by_cases h : k.val ≤ j.val
  · rw [matrixFlagData, stripFlagMinor, dite_eq_left h, dite_eq_left ⟨h, hj⟩]
    rfl
  · rw [matrixFlagData, stripFlagMinor, dite_eq_right h, dite_eq_right (fun h' ↦ h h'.1)]

/-- The upper-triangular entries are determined successively by their flag minors.
The cofactor of entry `(i,j)` is the preceding flag minor at order `i` and width `j`. -/
theorem eq_of_matrixFlagData_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    (hpos : ∀ k j : Fin (n + 1), k ≤ j → 0 < matrixFlagData A k j)
    (hflag : ∀ k j, matrixFlagData A k j = matrixFlagData B k j) :
    A = B := by
  ext i j
  generalize hs : i.val + j.val = s
  induction s using Nat.strong_induction_on generalizing i j with
  | ind s ih =>
    by_cases hji : j < i
    · rw [hA hji, hB hji]
    have hij : i.val ≤ j.val := le_of_not_gt hji
    let row (a : Fin (i.val + 1)) : Fin n := ⟨a.val, by omega⟩
    let col (a : Fin (i.val + 1)) : Fin n := ⟨j.val - i.val + a.val, by omega⟩
    let M := A.submatrix row col
    let N := B.submatrix row col
    let p := Fin.last i.val
    have hpRow : row p = i := by apply Fin.ext; rfl
    have hpCol : col p = j := by
      apply Fin.ext
      change j.val - i.val + i.val = j.val
      omega
    have hdet : M.det = N.det := by
      have h := hflag ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      rw [matrixFlagData, matrixFlagData, dite_eq_left (by simpa using hij),
        dite_eq_left (by simpa using hij)] at h
      change (A.submatrix (fun a : Fin (i.val + 1) ↦ ⟨a.val, by omega⟩)
        (fun a : Fin (i.val + 1) ↦ ⟨j.val + 1 - (i.val + 1) + a.val, by omega⟩)).det =
        (B.submatrix (fun a : Fin (i.val + 1) ↦ ⟨a.val, by omega⟩)
          (fun a : Fin (i.val + 1) ↦ ⟨j.val + 1 - (i.val + 1) + a.val, by omega⟩)).det at h
      simpa only [Nat.add_sub_add_right, M, N, row, col] using h
    have hminor (a : Fin (i.val + 1)) :
        (M.submatrix a.succAbove p.succAbove).det =
          (N.submatrix a.succAbove p.succAbove).det := by
      congr 1
      ext u v
      change A (row (a.succAbove u)) (col (p.succAbove v)) =
        B (row (a.succAbove u)) (col (p.succAbove v))
      apply ih _ _ _ _ rfl
      have hr := (a.succAbove u).isLt
      simp only [p, Fin.succAbove_last_apply]
      change (a.succAbove u).val + (j.val - i.val + v.val) < s
      omega
    have hentry (a : Fin (i.val + 1)) (ha : a ≠ p) : M a p = N a p := by
      change A (row a) (col p) = B (row a) (col p)
      rw [hpCol]
      apply ih _ _ _ _ rfl
      have ha' : a.val < i.val := by
        have h := Fin.lt_last_iff_ne_last.mpr ha
        exact h
      change a.val + j.val < s
      omega
    let term (Q : Matrix (Fin (i.val + 1)) (Fin (i.val + 1)) ℝ) (a : Fin (i.val + 1)) :=
      (-1 : ℝ) ^ (a.val + p.val) * Q a p * (Q.submatrix a.succAbove p.succAbove).det
    rw [Matrix.det_succ_column M p, Matrix.det_succ_column N p] at hdet
    change (∑ a, term M a) = ∑ a, term N a at hdet
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at hdet
    have hsum : (∑ a ∈ Finset.univ.erase p, term M a) =
        ∑ a ∈ Finset.univ.erase p, term N a := by
      apply Finset.sum_congr rfl
      intro a ha
      dsimp only [term]
      rw [hminor, hentry a (Finset.ne_of_mem_erase ha)]
    rw [hsum] at hdet
    have hterm := add_left_cancel hdet
    have hcoef : (M.submatrix p.succAbove p.succAbove).det =
        matrixFlagData A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
      rw [matrixFlagData, dite_eq_left hij]
      rw [show p.succAbove = Fin.castSucc from Fin.succAbove_last]
      rfl
    have hcoef_ne : (M.submatrix p.succAbove p.succAbove).det ≠ 0 := by
      rw [hcoef]
      exact (hpos _ _ hij).ne'
    dsimp only [term] at hterm
    rw [← hminor] at hterm
    have h := mul_left_cancel₀ (pow_ne_zero (p.val + p.val) (by norm_num : (-1 : ℝ) ≠ 0))
      (mul_right_cancel₀ hcoef_ne hterm)
    simpa only [M, N, Matrix.submatrix_apply, hpRow, hpCol] using h

private theorem stripTransfer_upperTriangular {n : ℕ} (rows : List (Fin n → ℝ)) :
    (stripTransfer rows).IsUpperTriangular := by
  induction rows with
  | nil =>
    intro a b hab
    change b < a at hab
    simp [stripTransfer, ne_of_gt hab]
  | cons w rows ih =>
    intro a b hab
    change b < a at hab
    rw [stripTransfer, List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hac : a ≤ c
    · change stripRowTransfer w a c * stripTransfer rows c b = 0
      rw [ih (hab.trans_le hac), mul_zero]
    · rw [stripRowTransfer, ite_eq_right hac, zero_mul]

private theorem measurable_matrixFlagData {n : ℕ} (k j : Fin (n + 1)) :
    Measurable fun A : Fin n → Fin n → ℝ ↦ matrixFlagData A k j := by
  by_cases h : k.val ≤ j.val
  · simp only [matrixFlagData, dite_eq_left h]
    apply Continuous.measurable
    refine (continuous_matrix fun a b ↦ ?_).matrix_det
    change Continuous (fun A : Fin n → Fin n → ℝ ↦
      A ⟨a.val, by omega⟩ ⟨j.val - k.val + b.val, by omega⟩)
    exact (continuous_apply _).comp (continuous_apply _)
  · simp only [matrixFlagData, dite_eq_right h]
    exact measurable_const

private def positiveFlagMatrices (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {A | Matrix.IsUpperTriangular A ∧
    ∀ k j : Fin (n + 1), k ≤ j → 0 < matrixFlagData A k j}

private theorem measurableSet_positiveFlagMatrices (n : ℕ) :
    MeasurableSet (positiveFlagMatrices n) := by
  rw [show positiveFlagMatrices n =
    (⋂ a : Fin n, ⋂ b : Fin n, {A : Fin n → Fin n → ℝ | b < a → A a b = 0}) ∩
    (⋂ k : Fin (n + 1), ⋂ j : Fin (n + 1),
      {A : Fin n → Fin n → ℝ | k ≤ j → 0 < matrixFlagData A k j}) from by
    ext A
    simp [positiveFlagMatrices, Matrix.IsUpperTriangular, Matrix.BlockTriangular]]
  refine (MeasurableSet.iInter fun a ↦ .iInter fun b ↦ ?_).inter
    (.iInter fun k ↦ .iInter fun j ↦ ?_)
  · by_cases h : b < a
    · simp only [h, true_implies]
      exact measurableSet_eq_fun ((measurable_pi_apply b).comp (measurable_pi_apply a))
        measurable_const
    · simp [h]
  · by_cases h : k ≤ j
    · simp only [h, true_implies]
      exact measurableSet_lt measurable_const (measurable_matrixFlagData k j)
    · simp [h]

private theorem exists_measurable_flagRecovery (n : ℕ) :
    ∃ recover : (Fin (n + 1) → Fin (n + 1) → ℝ) → (Fin n → Fin n → ℝ),
      Measurable recover ∧
      ∀ A ∈ positiveFlagMatrices n, recover (matrixFlagData A) = A := by
  classical
  let F : positiveFlagMatrices n → (Fin (n + 1) → Fin (n + 1) → ℝ) :=
    fun A ↦ matrixFlagData A.val
  let : StandardBorelSpace (positiveFlagMatrices n) :=
    (measurableSet_positiveFlagMatrices n).standardBorel
  have hF : MeasurableEmbedding F := by
    apply Measurable.measurableEmbedding
    · exact Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦
        (measurable_matrixFlagData k j).comp measurable_subtypeVal
    · intro A B h
      apply Subtype.ext
      exact eq_of_matrixFlagData_eq A.property.1 B.property.1 A.property.2
        (fun k j ↦ congrFun (congrFun h k) j)
  let recover (x : Fin (n + 1) → Fin (n + 1) → ℝ) : Fin n → Fin n → ℝ :=
    if hx : x ∈ Set.range F then (hF.equivRange.symm ⟨x, hx⟩).val else 0
  refine ⟨recover, ?_, ?_⟩
  · exact Measurable.dite (measurable_subtypeVal.comp hF.equivRange.symm.measurable)
      measurable_const hF.measurableSet_range
  · intro A hA
    let a : positiveFlagMatrices n := ⟨A, hA⟩
    change recover (F a) = A
    change (if hx : F a ∈ Set.range F then (hF.equivRange.symm ⟨F a, hx⟩).val else 0) = A
    rw [dite_eq_left ⟨a, rfl⟩]
    exact congrArg Subtype.val (hF.equivRange_symm_apply_mk a)

private def lowerEdgeCell {n : ℕ} (j : Fin (n + 1)) (r : ℕ) :
    GRSKLowerIndex (n + 1) :=
  ⟨grskDiagonalCell (Fin.last n) j r, by
    change j.val - r ≤ n - r
    exact Nat.sub_le_sub_right (by omega) _⟩

/-- Flag coordinates calculated from the logarithms of the lower triangular
pattern of a square output. -/
private noncomputable def grskAnchorFlagData {n : ℕ} (x : GRSKLowerIndex (n + 1) → ℝ)
    (k j : Fin (n + 2)) : ℝ :=
  if hk : k.val = 0 then 1
  else if h : k.val ≤ j.val then
    ∏ r ∈ Finset.range k.val, Real.exp (x (lowerEdgeCell ⟨j.val - 1, by omega⟩ r))
  else 0

private theorem measurable_grskAnchorFlagData (n : ℕ) :
    Measurable (@grskAnchorFlagData n) := by
  apply Measurable.of_eval
  intro k
  apply Measurable.of_eval
  intro j
  by_cases hk : k.val = 0
  · simp [grskAnchorFlagData, hk]
  · by_cases h : k.val ≤ j.val
    · simp only [grskAnchorFlagData, dite_eq_right hk, dite_eq_left h]
      fun_prop
    · simp [grskAnchorFlagData, hk, h]

private theorem grskAnchorFlagData_eq {n : ℕ} (w : GRSKRectangle (n + 1) (n + 1)) :
    grskAnchorFlagData (logArray (grskRestrictLower (geometricRSKRectangle _ _ w))) =
      matrixFlagData (stripTransfer (grskRows w le_rfl)) := by
  funext k j
  rw [matrixFlagData_stripTransfer]
  by_cases hk : k.val = 0
  · rw [grskAnchorFlagData, dite_eq_left hk, hk, stripFlagMinor_zero _ (by omega)]
  · by_cases h : k.val ≤ j.val
    · rw [grskAnchorFlagData, dite_eq_right hk, dite_eq_left h]
      let c : Fin (n + 1) := ⟨j.val - 1, by omega⟩
      have hc : c.val + 1 = j.val := by dsimp [c]; omega
      have hvalid : k.val ≤ min (Fin.last n).val c.val + 1 := by
        rw [Fin.val_last, min_eq_right (by have hc' := c.isLt; omega), hc]
        exact h
      rw [show (∏ r ∈ Finset.range k.val, Real.exp
          (logArray (grskRestrictLower (geometricRSKRectangle _ _ w)) (lowerEdgeCell c r))) =
          grskDiagonalProduct (geometricRSKRectangle _ _ w) (Fin.last n) c k.val from by
        simp only [grskDiagonalProduct, logArray, grskRestrictLower, lowerEdgeCell,
          Real.exp_log (Subtype.property _)]]
      rw [grskDiagonalProduct_eq_prefix_edge w (Fin.last n, c) (Or.inl rfl) hvalid,
        grskPrefixProduct_eq_grskFlag _ _ _ hvalid, grskFlag]
      change stripFlagMinor (grskRows w le_rfl) k.val (c.val + 1) = _
      rw [hc]
    · rw [grskAnchorFlagData, dite_eq_right hk, dite_eq_right h,
        stripFlagMinor, dite_eq_right (fun h' ↦ h h'.1)]

/-- The bottom gRSK pattern determines the transfer matrix through all rows.
The reconstruction is measurable in the logarithms of the bottom pattern. -/
theorem exists_measurable_grskAnchorTransfer (n : ℕ) :
    ∃ recover : (GRSKLowerIndex (n + 1) → ℝ) → (Fin (n + 1) → Fin (n + 1) → ℝ),
      Measurable recover ∧
      ∀ w : GRSKRectangle (n + 1) (n + 1),
        recover (logArray (grskRestrictLower (geometricRSKRectangle _ _ w))) =
          stripTransfer (grskRows w le_rfl) := by
  obtain ⟨recover, hmeas, hrecover⟩ := exists_measurable_flagRecovery (n + 1)
  refine ⟨recover ∘ grskAnchorFlagData, hmeas.comp (measurable_grskAnchorFlagData n), ?_⟩
  intro w
  rw [Function.comp_apply, grskAnchorFlagData_eq]
  apply hrecover
  refine ⟨stripTransfer_upperTriangular _, ?_⟩
  intro k j hkj
  rw [matrixFlagData_stripTransfer]
  exact stripFlagMinor_pos _ (grskRows_pos w le_rfl) (by rw [length_grskRows]; omega)
    hkj (by omega)

end HalfSpaceKPZ.Polymer
