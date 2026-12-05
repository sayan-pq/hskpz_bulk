module

public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorTransfer
public import HalfSpaceKPZ.Polymer.TowerStripInverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Recovering transfers from rectangular flag data -/

public section

open Finset Matrix MeasureTheory

namespace HalfSpaceKPZ.Polymer

private theorem entries_eq_of_flagData_prefix {n r : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    (hpos : ∀ k j : Fin (n + 1), k.val ≤ r → k ≤ j → 0 < matrixFlagData A k j)
    (hflag : ∀ k j : Fin (n+1), k.val ≤ r → matrixFlagData A k j = matrixFlagData B k j) :
    ∀ i j : Fin n, i.val < r → A i j = B i j := by
  intro i j hi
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
      have h := hflag ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by change i.val+1 ≤ r; omega)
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
      refine ih _ ?_ _ _ ?_ rfl
      · have hr := (a.succAbove u).isLt
        simp only [p, Fin.succAbove_last_apply]
        change (a.succAbove u).val + (j.val - i.val + v.val) < s
        omega
      · exact ((a.succAbove u).isLt).trans_le (by omega)
    have hentry (a : Fin (i.val + 1)) (ha : a ≠ p) : M a p = N a p := by
      change A (row a) (col p) = B (row a) (col p)
      rw [hpCol]
      refine ih _ ?_ _ _ ?_ rfl
      · have ha' : a.val < i.val := Fin.lt_last_iff_ne_last.mpr ha
        change a.val + j.val < s
        omega
      · exact a.isLt.trans_le (by omega)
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
      exact (hpos _ _ (by change i.val ≤ r; omega) hij).ne'
    dsimp only [term] at hterm
    rw [← hminor] at hterm
    have h := mul_left_cancel₀ (pow_ne_zero (p.val + p.val) (by norm_num : (-1 : ℝ) ≠ 0))
      (mul_right_cancel₀ hcoef_ne hterm)
    simpa only [M, N, Matrix.submatrix_apply, hpRow, hpCol] using h

private theorem stripTransfer_isUpperTriangular {n : ℕ} (rows : List (Fin n → ℝ)) :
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

private theorem matrix_eq_of_flagPrefix_eq {n r : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℝ}
    (hA : A*C = 1) (hB : B*D = 1) (hAT : A.IsUpperTriangular) (hBT : B.IsUpperTriangular)
    (hpos : ∀ k j : Fin (n+1), k.val ≤ r → k ≤ j → 0 < matrixFlagData A k j)
    (hdata : ∀ k j : Fin (n+1), k.val ≤ r → matrixFlagData A k j = matrixFlagData B k j)
    (hCUpper : ∀ i j : Fin n, j < i → C i j = 0) (hDUpper : ∀ i j : Fin n, j < i → D i j = 0)
    (hCBand : ∀ i j : Fin n, i.val+r < j.val → C i j = 0)
    (hDBand : ∀ i j : Fin n, i.val+r < j.val → D i j = 0)
    (hEdge : ∀ i j : Fin n, i.val+r = j.val → C i j = D i j) : A = B ∧ C = D := by
  classical
  have hpref := entries_eq_of_flagData_prefix hAT hBT hpos hdata
  have hCD : C = D := by
    ext i j
    let s := min r (j.val+1)
    let R (p : Fin s) : Fin n := ⟨p.val,by have := p.isLt; dsimp [s] at this; omega⟩
    let S (p : Fin s) : Fin n := ⟨j.val+1-s+p.val,by
      have := p.isLt
      dsimp [s] at this ⊢
      omega⟩
    let I : Finset (Fin n) := univ.image S
    let M := A.submatrix R S
    let P (p : Fin s) := C (S p) j - D (S p) j
    have hI (a : Fin n) : a ∈ I ↔ j.val+1-s ≤ a.val ∧ a.val ≤ j.val := by
      rw [mem_image]
      constructor
      · rintro ⟨p,_,rfl⟩
        have hp := p.isLt
        dsimp [S,s] at hp ⊢
        omega
      · rintro ⟨hl,hu⟩
        refine ⟨⟨a.val-(j.val+1-s),by dsimp [s] at hl ⊢; omega⟩,mem_univ _,Fin.ext ?_⟩
        dsimp [S,s] at hl ⊢
        omega
    have hOff (a : Fin n) (ha : a ∉ I) : C a j = D a j := by
      have hnot := mt (hI a).mpr ha
      by_cases hlt : j < a
      · exact (hCUpper a j hlt).trans (hDUpper a j hlt).symm
      have hbelow : a.val + r ≤ j.val := by
        dsimp [s] at hnot
        omega
      rcases hbelow.lt_or_eq with h | h
      · exact (hCBand a j h).trans (hDBand a j h).symm
      · exact hEdge a j h
    have hS : Function.Injective S := by
      intro a b hab
      apply Fin.ext
      have hv := congrArg Fin.val hab
      dsimp [S] at hv
      omega
    have hM : M.det ≠ 0 := by
      have h := hpos ⟨s,by dsimp [s]; omega⟩ ⟨j.val+1,by omega⟩
        (by change s ≤ r; exact min_le_left _ _) (by change s ≤ j.val+1; exact min_le_right _ _)
      rw [matrixFlagData, dite_eq_left (by change s ≤ j.val+1; exact min_le_right _ _)] at h
      exact h.ne'
    have hMP : M.mulVec P = 0 := by
      funext p
      have hRows (a : Fin n) : A (R p) a = B (R p) a :=
        hpref _ _ (p.isLt.trans_le (min_le_left _ _))
      have hEq : (A*C) (R p) j - (B*D) (R p) j = 0 := by rw [hA,hB,sub_self]
      simp_rw [Matrix.mul_apply, ← hRows, ← sum_sub_distrib, ← mul_sub] at hEq
      change (∑ q : Fin s, A (R p) (S q) * (C (S q) j-D (S q) j)) = 0
      calc
        _ = ∑ a ∈ I, A (R p) a * (C a j-D a j) := (sum_image (fun _ _ _ _ hh ↦ hS hh)).symm
        _ = ∑ a : Fin n, A (R p) a * (C a j-D a j) := sum_subset (subset_univ _) fun a _ ha ↦
          by rw [hOff a ha,sub_self,mul_zero]
        _ = 0 := hEq
    have hP : P = 0 := Matrix.mulVec_injective_of_det_ne_zero hM (hMP.trans (Matrix.mulVec_zero M).symm)
    by_cases hi : i ∈ I
    · obtain ⟨q,_,rfl⟩ := mem_image.mp hi
      exact sub_eq_zero.mp (congrFun hP q)
    · exact hOff i hi
  have hDet : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
    intro hz
    have he : B.det * D.det = 1 := by rw [← Matrix.det_mul,hB,Matrix.det_one]
    rw [hz,zero_mul] at he
    exact zero_ne_one he)
  have hD : D*B = 1 := by rw [← Matrix.inv_eq_right_inv hB, Matrix.nonsing_inv_mul _ hDet]
  refine ⟨?_,hCD⟩
  calc
    A = A * 1 := (mul_one _).symm
    _ = A * (D*B) := by rw [hD]
    _ = B := by rw [← mul_assoc, ← hCD, hA, one_mul]

private abbrev StripMatrix (n : ℕ) := Fin n → Fin n → ℝ

private def admissibleStrip (n r : ℕ) : Set (StripMatrix n × StripMatrix n) :=
  {p | Matrix.of p.1*Matrix.of p.2 = 1 ∧
    (∀ i j : Fin n, j < i → p.1 i j = 0) ∧
    (∀ k j : Fin (n+1), k.val ≤ r → k ≤ j → 0 < matrixFlagData p.1 k j) ∧
    (∀ i j : Fin n, j < i → p.2 i j = 0) ∧
    (∀ i j : Fin n, i.val+r < j.val → p.2 i j = 0) ∧
    (∀ i j : Fin n, i.val+r = j.val → p.2 i j = (-1:ℝ)^r)}

theorem continuous_towerMatrixFlagData {n : ℕ} (k j : Fin (n+1)) :
    Continuous (fun A : Fin n → Fin n → ℝ ↦ matrixFlagData A k j) := by
  by_cases hk : k.val ≤ j.val
  · simp only [matrixFlagData, dite_eq_left hk]
    apply Continuous.matrix_det
    refine continuous_matrix fun a b ↦ ?_
    change Continuous (fun A : StripMatrix n ↦ A ⟨a.val,by omega⟩ ⟨j.val-k.val+b.val,by omega⟩)
    exact (continuous_apply _).comp (continuous_apply _)
  · simp only [matrixFlagData, dite_eq_right hk]
    exact continuous_const

private theorem measurableSet_admissibleStrip (n r : ℕ) : MeasurableSet (admissibleStrip n r) := by
  let product (p : StripMatrix n × StripMatrix n) : StripMatrix n := Matrix.of p.1*Matrix.of p.2
  let one : StripMatrix n := (1 : Matrix (Fin n) (Fin n) ℝ)
  have hcontinuous : Continuous product := continuous_fst.matrix_mul continuous_snd
  have hprod : MeasurableSet {p : StripMatrix n × StripMatrix n | product p = one} :=
    measurableSet_eq_fun hcontinuous.measurable (measurable_const (a := one))
  have hflags : MeasurableSet (⋂ k : Fin (n+1), ⋂ j : Fin (n+1),
      {p : StripMatrix n × StripMatrix n | k.val ≤ r → k ≤ j → 0 < matrixFlagData p.1 k j}) := by
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hr : k.val ≤ r <;> by_cases hj : k ≤ j
    · simp only [hr,hj,true_implies]
      exact measurableSet_lt measurable_const ((continuous_towerMatrixFlagData k j).measurable.comp measurable_fst)
    · simp [hj]
    · simp [hr]
    · simp [hr]
  have hentry (side : StripMatrix n × StripMatrix n → StripMatrix n) (ms : Measurable side)
      (a : Fin n → Fin n → Prop) (b : ℝ) :
      MeasurableSet (⋂ i : Fin n, ⋂ j : Fin n, {p | a i j → side p i j = b}) := by
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases h : a i j
    · simp only [h,true_implies]
      exact measurableSet_eq_fun ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp ms)) measurable_const
    · simp [h]
  convert (hprod.inter ((hentry Prod.fst measurable_fst (fun i j ↦ j < i) 0).inter
    (hflags.inter ((hentry Prod.snd measurable_snd (fun i j ↦ j < i) 0).inter
      ((hentry Prod.snd measurable_snd (fun i j ↦ i.val+r < j.val) 0).inter
       (hentry Prod.snd measurable_snd (fun i j ↦ i.val+r = j.val) ((-1:ℝ)^r))))))) using 1
  ext p
  simp only [admissibleStrip, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, product, one]
  rfl

private theorem transferPair_mem_admissibleStrip {n : ℕ} (rows : List (Fin n → ℝ))
    (hw : ∀ r : Fin rows.length, ∀ c, 0 < rows[r] c) :
    (stripTransfer rows, stripInverse rows) ∈ admissibleStrip n rows.length := by
  refine ⟨stripTransfer_mul_stripInverse rows ?_, stripTransfer_isUpperTriangular rows, ?_,
    stripInverse_apply_eq_zero_of_lt rows, stripInverse_apply_eq_zero_of_width rows,
    stripInverse_apply_eq_pow_of_width rows⟩
  · intro w hw' i
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (hw ⟨k,hk⟩ i).ne'
  · intro k j hr hj
    rw [matrixFlagData_stripTransfer]
    exact stripFlagMinor_pos rows hw hr hj (Nat.lt_succ_iff.mp j.isLt)

/-- Recovering a strip transfer from its flag minors is measurable.  The
argument uses only the flag orders at or below the number of rows. -/
theorem exists_measurable_stripTransfer_of_flagPrefix (n r : ℕ) :
    ∃ recover : (Fin (n+1) → Fin (n+1) → ℝ) → (Fin n → Fin n → ℝ),
      Measurable recover ∧ ∀ (rows : List (Fin n → ℝ)), rows.length = r →
        (∀ j : Fin rows.length, ∀ c, 0 < rows[j] c) →
        recover (fun k j ↦ if k.val ≤ r then stripFlagMinor rows k.val j.val else 0) = stripTransfer rows := by
  classical
  let F (p : admissibleStrip n r) (k j : Fin (n+1)) :=
    if k.val ≤ r then matrixFlagData p.val.1 k j else 0
  let : StandardBorelSpace (admissibleStrip n r) := (measurableSet_admissibleStrip n r).standardBorel
  have mF : Measurable F := by
    refine Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ ?_
    dsimp [F]
    split_ifs
    · exact (continuous_towerMatrixFlagData k j).measurable.comp (measurable_fst.comp measurable_subtypeVal)
    · exact measurable_const
  have hF : MeasurableEmbedding F := mF.measurableEmbedding (by
    intro p q hpq
    have hp := p.property
    have hq := q.property
    obtain ⟨hp₁,hp₂,hp₃,hp₄,hp₅,hp₆⟩ := hp
    obtain ⟨hq₁,hq₂,_,hq₄,hq₅,hq₆⟩ := hq
    have hf (k j : Fin (n+1)) (hk : k.val ≤ r) : matrixFlagData p.val.1 k j = matrixFlagData q.val.1 k j := by
      have h := congrFun (congrFun hpq k) j
      simpa only [F,ite_eq_left hk] using h
    have he := matrix_eq_of_flagPrefix_eq hp₁ hq₁ hp₂ hq₂ hp₃ hf hp₄ hq₄ hp₅ hq₅
      (fun i j hij ↦ (hp₆ i j hij).trans (hq₆ i j hij).symm)
    exact Subtype.ext (Prod.ext he.1 he.2))
  let recover (x : Fin (n+1) → Fin (n+1) → ℝ) : StripMatrix n :=
    if hx : x ∈ Set.range F then (hF.equivRange.symm ⟨x,hx⟩).val.1 else 0
  refine ⟨recover, Measurable.dite (measurable_fst.comp (measurable_subtypeVal.comp hF.equivRange.symm.measurable))
    measurable_const hF.measurableSet_range, ?_⟩
  intro rows hr hw
  let p : admissibleStrip n r := ⟨(stripTransfer rows,stripInverse rows),hr ▸ transferPair_mem_admissibleStrip rows hw⟩
  have he : (fun k j : Fin (n+1) ↦ if k.val ≤ r then stripFlagMinor rows k.val j.val else 0) = F p := by
    funext k j
    simp only [F,p,matrixFlagData_stripTransfer]
  rw [he]
  change (if hx : F p ∈ Set.range F then (hF.equivRange.symm ⟨F p,hx⟩).val.1 else 0) = p.val.1
  rw [dite_eq_left ⟨p,rfl⟩]
  exact congrArg (fun q : admissibleStrip n r ↦ q.val.1) (hF.equivRange_symm_apply_mk p)

end HalfSpaceKPZ.Polymer
