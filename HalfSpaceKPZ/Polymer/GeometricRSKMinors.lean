module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Determinant identities for geometric RSK -/

public section

open Matrix
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- A rectangular matrix with one extra row satisfies the signed cofactor
relation when paired with any linear functional on its row vectors. -/
theorem sum_signed_maximalMinors_mul_rowFunctional_eq_zero {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin k) R) (L : (Fin k → R) →ₗ[R] R) :
    (∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) * L (A i) *
      (A.submatrix i.succAbove id).det) = 0 := by
  classical
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) R := fun i ↦ Fin.cons (L (A i)) (A i)
  let c : Fin (k + 1) → R := Fin.cons 0 fun j ↦ L (Pi.single j 1)
  have hrow (i : Fin (k + 1)) : (∑ j, c j • B i j) = B i 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c, B, Fin.cons_zero, Fin.cons_succ, smul_eq_mul, zero_mul, zero_add]
    have hin (j : Fin k) : (∑ a : Fin k, (A i a) • Pi.single a (1 : R)) j = A i j := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, mul_one]
      · intro a _ haj
        simp only [Pi.single_eq_of_ne haj.symm, mul_zero]
      · simp
    have hA : (∑ a : Fin k, A i a • Pi.single a (1 : R)) = A i := funext hin
    calc
      _ = L (∑ a : Fin k, A i a • Pi.single a (1 : R)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by simp only [map_smul, smul_eq_mul, mul_comm]
      _ = _ := congrArg L hA
  have hdet : B.det = 0 := by
    have h := Matrix.det_updateCol_sum B 0 c
    simpa only [show (fun i ↦ ∑ j, c j • B i j) = (fun i ↦ B i 0) from funext hrow,
      Matrix.updateCol_eq_self, c, Fin.cons_zero, zero_smul] using h
  rw [Matrix.det_succ_column_zero] at hdet
  exact hdet

/-- The determinant with two varying rows and a shared tail of fixed rows. -/
@[expose] noncomputable def detConsRows {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin (n + 2) → R) (a b : Fin (n + 2) → R) : R :=
  Matrix.det (Fin.cons a (Fin.cons b U))

private theorem update_row_zero_cons {R : Type*} [Zero R] {n : ℕ}
    (w : Fin n → Fin (n + 1) → R) (f : Fin (n + 1) → R) :
    Matrix.updateRow (Matrix.of (Fin.cons (0 : Fin (n + 1) → R) w)) 0 f = Matrix.of (Fin.cons f w) := by
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · rw [Matrix.updateRow_apply, ite_eq_left rfl]
    rfl
  · rw [Matrix.updateRow_apply, ite_eq_right (Fin.succ_ne_zero i)]
    rfl

private noncomputable def detConsRowsLin {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin (n + 2) → R) (e : Fin (n + 2) → R) :
    (Fin (n + 2) → R) →ₗ[R] R where
  toFun a := detConsRows U a e
  map_add' a b := by
    change detConsRows U (a + b) e = detConsRows U a e + detConsRows U b e
    let M : Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.of (Fin.cons 0 (Fin.cons e U))
    have h (f) : (Matrix.updateRow M 0 f).det = detConsRows U f e :=
      congrArg Matrix.det (update_row_zero_cons (Fin.cons e U) f)
    rw [← h (a + b), ← h a, ← h b, Matrix.det_updateRow_add]
  map_smul' c a := by
    change detConsRows U (c • a) e = c * detConsRows U a e
    let M : Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.of (Fin.cons 0 (Fin.cons e U))
    have h (f) : (Matrix.updateRow M 0 f).det = detConsRows U f e :=
      congrArg Matrix.det (update_row_zero_cons (Fin.cons e U) f)
    rw [← h (c • a), ← h a, Matrix.det_updateRow_smul]

private theorem detConsRows_fixedRow_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin (n + 2) → R) (e : Fin (n + 2) → R) (i : Fin n) :
    detConsRows U (U i) e = 0 := by
  apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ.succ)
  · exact (Fin.succ_ne_zero _).symm
  · rfl

/-- The shared-row Plücker relation used in the geometric Greene recurrence. -/
theorem detConsRows_plucker {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin (n + 2) → R) (a b c e : Fin (n + 2) → R) :
    detConsRows U a c * detConsRows U b e =
      detConsRows U b c * detConsRows U a e + detConsRows U a b * detConsRows U c e := by
  classical
  let A : Matrix (Fin (n + 3)) (Fin (n + 2)) R := Fin.cons a (Fin.cons b (Fin.cons c U))
  let L := detConsRowsLin U e
  have hA₀ : A.submatrix (0 : Fin (n + 3)).succAbove id = Fin.cons b (Fin.cons c U) := rfl
  have hA₁ : A.submatrix (1 : Fin (n + 3)).succAbove id = Fin.cons a (Fin.cons c U) := by
    ext i j
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rfl
    · simp [A, Matrix.submatrix]
  have hA₂ : A.submatrix (2 : Fin (n + 3)).succAbove id = Fin.cons a (Fin.cons b U) := by
    ext i j
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · rfl
      · change A ((1 : Fin (n + 2)).succ.succAbove i.succ.succ) j = U i j
        rw [Fin.succ_succAbove_succ, Fin.one_succAbove_succ]
        rfl
  have hsum := sum_signed_maximalMinors_mul_rowFunctional_eq_zero A L
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
  have hzero : (∑ i : Fin n, (-1 : R) ^ (i.succ.succ.succ : ℕ) * L (A i.succ.succ.succ) *
        (A.submatrix i.succ.succ.succ.succAbove id).det) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change (-1 : R) ^ (i.succ.succ.succ : ℕ) * detConsRows U (U i) e * _ = 0
    rw [detConsRows_fixedRow_eq_zero, mul_zero, zero_mul]
  rw [hzero] at hsum
  have hd₀ : (A.submatrix (0 : Fin (n + 3)).succAbove id).det = detConsRows U b c := congrArg Matrix.det hA₀
  have hd₁ : (A.submatrix (1 : Fin (n + 3)).succAbove id).det = detConsRows U a c := congrArg Matrix.det hA₁
  have hd₂ : (A.submatrix (2 : Fin (n + 3)).succAbove id).det = detConsRows U a b := congrArg Matrix.det hA₂
  have hval₁ : ((1 : Fin (n + 3)) : ℕ) = 1 := Fin.val_one (n + 1)
  have hval₂ : ((2 : Fin (n + 3)) : ℕ) = 2 := Fin.val_two
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hd₀, hd₁, hd₂, hval₁, hval₂,
    show L (A 0) = detConsRows U a e from rfl, show L (A 1) = detConsRows U b e from rfl,
    show L (A 2) = detConsRows U c e from rfl, add_zero] at hsum
  norm_num at hsum
  linear_combination -hsum

/-- Replace all but the first column by its difference with the preceding
column. This is right multiplication by an upper unitriangular matrix. -/
@[expose] def backwardColumnDifferences {R : Type*} [Sub R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦ Fin.cases (A i 0) (fun j' ↦ A i j'.succ - A i j'.castSucc) j

/-- Passing to backward column differences does not change the determinant. -/
theorem det_backwardColumnDifferences {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (backwardColumnDifferences A).det = A.det := by
  classical
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j ↦
    Fin.cases (if i = 0 then 1 else 0)
      (fun r ↦ (if i = r.succ then 1 else 0) - if i = r.castSucc then 1 else 0) j
  have htri : D.IsUpperTriangular := by
    intro i j h
    change j < i at h
    revert h
    refine Fin.cases ?_ (fun r ↦ ?_) j
    · intro h
      change (if i = 0 then (1 : R) else 0) = 0
      exact ite_eq_right (ne_of_gt h)
    · intro h
      change (if i = r.succ then (1 : R) else 0) -
          (if i = r.castSucc then 1 else 0) = 0
      exact sub_eq_zero.mpr (by rw [ite_eq_right (ne_of_gt h),
        ite_eq_right (ne_of_gt (Fin.castSucc_lt_succ.trans h))])
  have hdiag (j : Fin (n + 1)) : D j j = 1 := by
    refine Fin.cases ?_ (fun r ↦ ?_) j
    · simp [D]
    · simp [D, ne_of_gt (Fin.castSucc_lt_succ (i := r))]
  have hd : D.det = 1 := by rw [Matrix.det_of_isUpperTriangular htri]; simp [hdiag]
  have heq : backwardColumnDifferences A = A * D := by
    ext i j
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun r ↦ ?_) j
    · change A i 0 = ∑ c, A i c * (if c = 0 then (1 : R) else 0)
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    · change A i r.succ - A i r.castSucc =
        ∑ c, A i c * ((if c = r.succ then (1 : R) else 0) - if c = r.castSucc then (1 : R) else 0)
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [heq, Matrix.det_mul, hd, mul_one]

/-- Drop the last coordinate of the row vectors before taking the determinant
with one leading row and a common tail. -/
@[expose] def projectedTailDet {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin (n + 2) → R) (v : Fin (n + 2) → R) : R :=
  (Matrix.of (fun i j : Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ Fin (n + 2) → R) v U i j.castSucc)).det

private theorem detConsRows_last_coordinate {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin (n + 2) → R) (v : Fin (n + 2) → R) :
    detConsRows U v (fun i ↦ if i = Fin.last (n + 1) then 1 else 0) =
      (-1 : R) ^ (n + 2) * projectedTailDet U v := by
  classical
  let e (i : Fin (n + 2)) : R := if i = Fin.last (n + 1) then 1 else 0
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.of (Fin.cons v (Fin.cons e U))
  have hminor : A.submatrix (1 : Fin (n + 2)).succAbove (Fin.last (n + 1)).succAbove =
      Matrix.of (fun i j : Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ Fin (n + 2) → R) v U i j.castSucc) := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_last]
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rfl
    · rw [show (1 : Fin (n + 2)).succAbove k.succ = k.succ.succ by
        rw [Fin.one_succAbove_succ]]
      rfl
  change A.det = _
  rw [Matrix.det_succ_row A (1 : Fin (n + 2))]
  have he (j : Fin (n + 2)) : A 1 j = if j = Fin.last (n + 1) then 1 else 0 := rfl
  simp only [he, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), hminor, projectedTailDet, Fin.val_last, Fin.val_one]
  congr 2
  omega

/-- The Plücker relation with the three smaller minors obtained by deleting
the last coordinate, as in the column-normalization proof for Greene. -/
theorem detConsRows_projectedTail_plucker {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (U : Fin n → Fin (n + 2) → R) (a b c : Fin (n + 2) → R) :
    detConsRows U a c * projectedTailDet U b =
      detConsRows U b c * projectedTailDet U a + detConsRows U a b * projectedTailDet U c := by
  have h := detConsRows_plucker U a b c (fun i ↦ if i = Fin.last (n + 1) then 1 else 0)
  simp_rw [detConsRows_last_coordinate] at h
  apply mul_left_cancel₀ (pow_ne_zero (n + 2) (neg_ne_zero.mpr (one_ne_zero : (1 : R) ≠ 0)))
  linear_combination h

/-- Moving the second row to the last position contributes the common
rotation sign in the normalized strip recurrence. -/
theorem det_cons_snoc_rows {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin (n + 2) → R) (a c : Fin (n + 2) → R) :
    (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n + 2) → R) a (Fin.snoc U c))).det =
       (-1 : R) ^ n * detConsRows U a c := by
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.Perm.decomposeFin.symm (0, finRotate (n + 1))
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.of (Fin.cons a (Fin.cons c U))
  have hM : M.submatrix σ id = Matrix.of (Fin.cons a (Fin.snoc U c)) := by
    ext i j
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · simp [σ, M]
    · simp only [σ, M, Matrix.submatrix_apply, id_eq, Equiv.Perm.decomposeFin_symm_apply_succ,
        Equiv.swap_self, Equiv.refl_apply, Matrix.of_apply, Fin.cons_succ]
      exact congrFun (congrFun (Fin.snoc_eq_cons_rotate U c).symm r) j
  rw [← hM, Matrix.det_permute σ, show M.det = detConsRows U a c from rfl]
  simp [σ, sign_finRotate]

/-- The same rotation after dropping the last coordinate and one leading
row has the same sign. -/
theorem det_projected_snoc_rows {R : Type*} [CommRing R] {n : ℕ}
    (U : Fin n → Fin (n + 2) → R) (c : Fin (n + 2) → R) :
    (Matrix.of (fun i j : Fin (n + 1) ↦
      Fin.snoc (α := fun _ ↦ Fin (n + 2) → R) U c i j.castSucc)).det =
      (-1 : R) ^ n * projectedTailDet U c := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of
    (fun i j ↦ Fin.cons (α := fun _ ↦ Fin (n + 2) → R) c U i j.castSucc)
  have hM : M.submatrix (finRotate (n + 1)) id =
      Matrix.of (fun i j : Fin (n + 1) ↦ Fin.snoc (α := fun _ ↦ Fin (n + 2) → R) U c i j.castSucc) := by
    ext i j
    exact congrFun (congrFun (Fin.snoc_eq_cons_rotate U c).symm i) j.castSucc
  rw [← hM, Matrix.det_permute _, show M.det = projectedTailDet U c from rfl]
  simp [sign_finRotate]

/-- The normalized determinant recurrence after taking backward differences.
The common tail represents all the interior difference columns. -/
theorem det_greene_normalized {R : Type*} [CommRing R] {n : ℕ} [IsDomain R]
    (U : Fin n → Fin (n + 2) → R) (a b c : Fin (n + 2) → R) :
    (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n + 2) → R) a (Fin.snoc U c))).det *
        projectedTailDet U b =
      (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n + 2) → R) b (Fin.snoc U c))).det *
        projectedTailDet U a +
      detConsRows U a b * (Matrix.of (fun i j : Fin (n + 1) ↦
        Fin.snoc (α := fun _ ↦ Fin (n + 2) → R) U c i j.castSucc)).det := by
  rw [det_cons_snoc_rows, det_cons_snoc_rows, det_projected_snoc_rows]
  linear_combination (-1 : R) ^ n * detConsRows_projectedTail_plucker U a b c

private theorem det_fin_row_differences {R : Type*} [CommRing R] {n : ℕ}
    (B : Fin (n + 1) → Fin (n + 1) → R) :
    (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n + 1) → R) (B 0)
      (fun i ↦ B i.succ - B i.castSucc))).det = (Matrix.of B).det := by
  have h : backwardColumnDifferences ((Matrix.of B)ᵀ) =
      (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n + 1) → R) (B 0)
        (fun i ↦ B i.succ - B i.castSucc)))ᵀ := by
    ext i j
    refine Fin.cases ?_ (fun r ↦ ?_) j
    · rfl
    · rfl
  simpa only [h, Matrix.det_transpose] using det_backwardColumnDifferences ((Matrix.of B)ᵀ)

/-- Greene's normalized recurrence on a contiguous window, written with
each column vector stored as a row. This form precedes the rescaling by
the products of row weights in the strip transfer equation. -/
theorem det_greene_window_differences {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (B : Fin (n + 3) → Fin (n + 2) → R) :
    let δ (i : Fin (n + 2)) := B i.succ - B i.castSucc
    let small (x : Fin (n + 1) → Fin (n + 2) → R) :=
      (Matrix.of (fun i j : Fin (n + 1) ↦ x i j.castSucc)).det
    (Matrix.of (fun i : Fin (n + 2) ↦ B i.succ)).det * small (fun i ↦ δ i.castSucc) =
      (Matrix.of δ).det * small (fun i ↦ B i.castSucc.succ) +
      (Matrix.of (fun i : Fin (n + 2) ↦ B i.castSucc)).det * small (fun i ↦ δ i.succ) := by
  intro δ small
  let U (i : Fin n) := δ i.castSucc.succ
  let a := B (0 : Fin (n + 2)).succ
  let b := δ 0
  let c := δ (Fin.last (n + 1))
  have hδ : (Matrix.of δ).det =
      (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n + 2) → R) b (Fin.snoc U c))).det := by
    congr 1
    funext i j
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.lastCases with
      | last => simp [c, Fin.succ_last]
      | cast i => simp [U]
  have hLarge₁ : (Matrix.of (fun i : Fin (n + 2) ↦ B i.succ)).det =
      (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n + 2) → R) a (Fin.snoc U c))).det := by
    rw [← det_fin_row_differences (fun i : Fin (n + 2) ↦ B i.succ)]
    congr 1
    funext i j
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.lastCases with
      | last => simp [c, δ, ← Fin.castSucc_succ, Fin.succ_last]
      | cast i => simp [U, δ, Fin.castSucc_succ]
  have hLarge₀ : (Matrix.of (fun i : Fin (n + 2) ↦ B i.castSucc)).det = detConsRows U a b := by
    rw [← det_fin_row_differences (fun i : Fin (n + 2) ↦ B i.castSucc)]
    let M : Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.of
      (Fin.cons (α := fun _ ↦ Fin (n + 2) → R) (B 0) (Fin.cons b U))
    have hM : (Matrix.of (Fin.cons (α := fun _ ↦ Fin (n + 2) → R)
      (B ((0 : Fin (n + 2)).castSucc)) (fun i : Fin (n + 1) ↦ B i.succ.castSucc - B i.castSucc.castSucc))) = M := by
      ext i j
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        induction i using Fin.cases with
        | zero => rfl
        | succ i => simp [M, U, δ, Fin.castSucc_succ]
    rw [hM, ← Matrix.det_updateRow_add_self M (i := 0) (j := 1) (by simp)]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · simp [M, a, b, δ]
    · rw [Matrix.updateRow_ne (Fin.succ_ne_zero r)]
      rfl
  have hSmallδ : small (fun i ↦ δ i.castSucc) = projectedTailDet U b := by
    unfold small projectedTailDet
    congr 1
    funext i j
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · rfl
    · simp [U]
  have hSmallB : small (fun i ↦ B i.castSucc.succ) = projectedTailDet U a := by
    unfold small projectedTailDet
    rw [← det_fin_row_differences (fun i j : Fin (n + 1) ↦ B i.castSucc.succ j.castSucc)]
    congr 1
    funext i j
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · rfl
    · simp [U, δ, Fin.castSucc_succ]
  have hSmallδ' : small (fun i ↦ δ i.succ) =
      (Matrix.of (fun i j : Fin (n + 1) ↦
        Fin.snoc (α := fun _ ↦ Fin (n + 2) → R) U c i j.castSucc)).det := by
    unfold small
    congr 1
    funext i j
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · simp [c, Fin.succ_last]
    · simp [U]
  rw [hδ, hLarge₁, hLarge₀, hSmallδ, hSmallB, hSmallδ']
  exact det_greene_normalized U a b c

/-- Restore the row-product factors in the normalized Greene determinant
identity. The hypothesis is the one-step transfer column equation on the
selected window. -/
theorem det_greene_rescale_window {K : Type*} [Field K] {n : ℕ}
    (C : Fin (n + 3) → Fin (n + 2) → K) (D : Fin (n + 2) → Fin (n + 2) → K)
    (w : Fin (n + 2) → K) (P : Fin (n + 3) → K) (hP : ∀ j, P j ≠ 0)
    (hprod : ∀ i : Fin (n + 2), P i.succ = P i.castSucc * w i)
    (hrow : ∀ i : Fin (n + 2), ∀ j : Fin (n + 2), C i.succ j = w i * (D i j + C i.castSucc j)) :
    let small (x : Fin (n + 1) → Fin (n + 2) → K) :=
      (Matrix.of (fun i j : Fin (n + 1) ↦ x i j.castSucc)).det
    (Matrix.of (fun i : Fin (n + 2) ↦ C i.succ)).det * small (fun i ↦ D i.castSucc) =
      w (Fin.last (n + 1)) *
        ((Matrix.of D).det * small (fun i ↦ C i.castSucc.succ) +
         (Matrix.of (fun i : Fin (n + 2) ↦ C i.castSucc)).det * small (fun i ↦ D i.succ)) := by
  intro small
  let B (i : Fin (n + 3)) (j : Fin (n + 2)) := C i j / P i
  let δ (i : Fin (n + 2)) := B i.succ - B i.castSucc
  have hC (i : Fin (n + 3)) (j : Fin (n + 2)) : C i j = P i * B i j := by
    unfold B
    field_simp [hP i]
  have hD (i : Fin (n + 2)) (j : Fin (n + 2)) : D i j = P i.castSucc * δ i j := by
    have hw : w i ≠ 0 := fun he ↦ hP i.succ (by rw [hprod, he, mul_zero])
    change D i j = P i.castSucc * (C i.succ j / P i.succ - C i.castSucc j / P i.castSucc)
    rw [hrow, hprod]
    field_simp [hP i.castSucc, hw]
    ring
  have scaleC (e : Fin (n + 2) → Fin (n + 3)) :
      (Matrix.of (fun i ↦ C (e i))).det =
        (∏ i, P (e i)) * (Matrix.of (fun i ↦ B (e i))).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    funext i j
    exact hC _ _
  have scaleD : (Matrix.of D).det = (∏ i : Fin (n + 2), P i.castSucc) * (Matrix.of δ).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    funext i j
    exact hD i j
  have scaleSmallC (e : Fin (n + 1) → Fin (n + 3)) :
      small (fun i ↦ C (e i)) = (∏ i, P (e i)) * small (fun i ↦ B (e i)) := by
    unfold small
    rw [← Matrix.det_mul_column]
    congr 1
    funext i j
    exact hC _ _
  have scaleSmallD (e : Fin (n + 1) → Fin (n + 2)) :
      small (fun i ↦ D (e i)) = (∏ i, P (e i).castSucc) * small (fun i ↦ δ (e i)) := by
    unfold small
    rw [← Matrix.det_mul_column]
    congr 1
    funext i j
    exact hD _ _
  have hscale :
      (∏ i : Fin (n + 2), P i.succ) * (∏ i : Fin (n + 1), P i.castSucc.castSucc) =
      w (Fin.last (n + 1)) * (∏ i : Fin (n + 2), P i.castSucc) *
        (∏ i : Fin (n + 1), P i.castSucc.succ) := by
    rw [Fin.prod_univ_castSucc (fun i : Fin (n + 2) ↦ P i.succ),
      Fin.prod_univ_castSucc (fun i : Fin (n + 2) ↦ P i.castSucc), hprod]
    ring
  have hG :
      (Matrix.of (fun i : Fin (n + 2) ↦ B i.succ)).det * small (fun i ↦ δ i.castSucc) =
      (Matrix.of δ).det * small (fun i ↦ B i.castSucc.succ) +
      (Matrix.of (fun i : Fin (n + 2) ↦ B i.castSucc)).det * small (fun i ↦ δ i.succ) :=
    det_greene_window_differences B
  rw [scaleC, scaleC, scaleD, scaleSmallC, scaleSmallD, scaleSmallD]
  simp only [Fin.castSucc_succ]
  linear_combination
    (w (Fin.last (n + 1)) * (∏ i : Fin (n + 2), P i.castSucc) *
      (∏ i : Fin (n + 1), P i.castSucc.succ)) * hG +
    ((Matrix.of (fun i : Fin (n + 2) ↦ B i.succ)).det * small (fun i ↦ δ i.castSucc)) * hscale

end HalfSpaceKPZ.Polymer
