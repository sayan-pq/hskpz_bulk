import AggarwalHuang.EynardMehtaFinite
import Mathlib.GroupTheory.Perm.Fin

/-!
# Determinant of a full configuration in a finite chain

Every observation time contributes the same number of sites. Block
elimination reduces the extended-kernel determinant to the endpoint
evaluation determinants and the intervening transition determinants.
-/

namespace AggarwalHuang

open Matrix Equiv

noncomputable section

private def timeBlocks {α ι : Type*} (B : α → α → Matrix ι ι ℝ) :
    Matrix (α × ι) (α × ι) ℝ :=
  Matrix.of fun i j => B i.1 j.1 i.2 j.2

private theorem timeBlocks_mul {α ι : Type*} [Fintype α] [Fintype ι]
    (A B : α → α → Matrix ι ι ℝ) :
    timeBlocks A * timeBlocks B = timeBlocks (fun i j => ∑ k, A i k * B k j) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [timeBlocks,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply]

private theorem det_timeBlocks {α ι : Type*} [Fintype α] [Fintype ι] [LinearOrder α]
    [DecidableEq ι] (B : α → α → Matrix ι ι ℝ)
    (hB : ∀ i j, j < i → B i j = 0) :
    (timeBlocks B).det = ∏ i, (B i i).det := by
  have hTri : (timeBlocks B).BlockTriangular Prod.fst := by
    intro i j h
    simp [timeBlocks,hB i.1 j.1 h]
  rw [hTri.det_fintype]
  apply Finset.prod_congr rfl
  intro k _
  let e : ι ≃ {i : α × ι // i.1 = k} :=
    ⟨fun i => ⟨(k,i),rfl⟩, fun i => i.val.2, fun _ => rfl,
      fun ⟨⟨i,a⟩,h⟩ => by dsimp at h; subst i; rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl

private theorem finRotate_symm_zero (m : ℕ) :
    (finRotate (m+1)).symm 0 = Fin.last m :=
  (Equiv.symm_apply_eq _).mpr (finRotate_last (n := m)).symm

private theorem finRotate_symm_succ {m : ℕ} (i : Fin m) :
    (finRotate (m+1)).symm i.succ = i.castSucc := by
  apply (Equiv.symm_apply_eq _).mpr
  symm
  exact finRotate_of_lt i.isLt

private theorem det_chain_transition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (V : Fin (m+1) → Matrix ι ι ℝ)
    (P : Fin (m+1) → Fin (m+1) → Matrix ι ι ℝ)
    (hP : ∀ i j, j ≤ i → P i j = 0) :
    (timeBlocks (fun i j => if i = Fin.last m then V j else -P i j)).det =
      (V 0).det * ∏ i : Fin m, (P i.castSucc i.succ).det := by
  let W := timeBlocks (fun i j => if i = Fin.last m then V j else -P i j)
  let F : Equiv.Perm (Fin (m+1) × ι) :=
    Equiv.prodCongrLeft fun _ => (finRotate (m+1)).symm
  let B : Fin (m+1) → Fin (m+1) → Matrix ι ι ℝ := fun i j =>
    if i = 0 then V j else -P ((finRotate (m+1)).symm i) j
  have hB : ∀ i j, j < i → B i j = 0 := by
    intro i j hij
    refine Fin.cases ?_ (fun k hk => ?_) i hij
    · intro h
      exact (Fin.not_lt_zero _ h).elim
    · have hjk : j ≤ k.castSucc := by
        change j.val ≤ k.val
        change j.val < k.val+1 at hk
        omega
      simp only [B,Fin.succ_ne_zero,if_false,finRotate_symm_succ,hP _ _ hjk,neg_zero]
  have hFB : W.submatrix F id = timeBlocks B := by
    ext ⟨i,a⟩ ⟨j,b⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [W,F,B,timeBlocks,Matrix.submatrix_apply,Matrix.of_apply,id_eq,
        Equiv.prodCongrLeft_apply,finRotate_symm_zero,ite_true]
    · have hne : k.castSucc ≠ Fin.last m := by
        intro h
        have hv := congrArg Fin.val h
        change k.val = m at hv
        omega
      simp only [W,F,B,timeBlocks,Matrix.submatrix_apply,Matrix.of_apply,id_eq,
        Equiv.prodCongrLeft_apply,finRotate_symm_succ,hne,Fin.succ_ne_zero,if_false]
  let s : ℝ := ((Equiv.Perm.sign F : ℤ) : ℝ)
  have hs : s = ∏ _ : Fin m, (-1 : ℝ)^Fintype.card ι := by
    simp [s,F,Equiv.Perm.sign_prodCongrLeft,sign_finRotate]
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have hs' : s ≠ 0 := by
    rw [hs]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num)
  have hDiag (k : Fin m) : B k.succ k.succ = -P k.castSucc k.succ := by
    simp only [B,Fin.succ_ne_zero,if_false,finRotate_symm_succ]
  have hDet := Matrix.det_permute F W
  rw [hFB,det_timeBlocks B hB,Fin.prod_univ_succ] at hDet
  have hD0 : B 0 0 = V 0 := by simp [B]
  simp_rw [hD0,hDiag,Matrix.det_neg,Finset.prod_mul_distrib] at hDet
  change _ = s * W.det at hDet
  change W.det = _
  apply mul_left_cancel₀ hs'
  rw [← hDet,hs]
  ring

/-- The extended-kernel determinant on a full configuration factors
into two endpoint determinants and all consecutive transition determinants. -/
theorem det_timeOrdered_projection_sub_transition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (U V : Fin (m+1) → Matrix ι ι ℝ)
    (P : Fin (m+1) → Fin (m+1) → Matrix ι ι ℝ)
    (hP : ∀ i j, j ≤ i → P i j = 0) :
    (Matrix.of fun i j : Fin (m+1) × ι =>
      (U i.1 * V j.1 - P i.1 j.1) i.2 j.2).det =
      (U (Fin.last m)).det * (V 0).det * ∏ i : Fin m, (P i.castSucc i.succ).det := by
  let last := Fin.last m
  let L : Fin (m+1) → Fin (m+1) → Matrix ι ι ℝ := fun i j =>
    if j = last then U i else if i = j then 1 else 0
  let W : Fin (m+1) → Fin (m+1) → Matrix ι ι ℝ := fun i j =>
    if i = last then V j else -P i j
  have hW : (timeBlocks W).det = (V 0).det * ∏ i : Fin m, (P i.castSucc i.succ).det :=
    det_chain_transition V P hP
  have hL : (timeBlocks L).det = (U last).det := by
    rw [det_timeBlocks]
    · rw [Fin.prod_univ_castSucc]
      have h (i : Fin m) : (L i.castSucc i.castSucc).det = 1 := by
        have hne : i.castSucc ≠ last := by
          intro h
          have hv := congrArg Fin.val h
          change i.val = m at hv
          omega
        simp [L,hne]
      simp only [h,Finset.prod_const_one,one_mul]
      exact congrArg Matrix.det (if_pos (show Fin.last m = last from rfl))
    · intro i j hij
      have hne : j ≠ last := fun h => (not_lt_of_ge (Fin.le_last i)) (by simpa [h,last] using hij)
      simp [L,hne,hij.ne']
  have hFactor : timeBlocks L * timeBlocks W =
      timeBlocks (fun i j => U i * V j - P i j) := by
    rw [timeBlocks_mul]
    apply congrArg timeBlocks
    funext i j
    have hSplit : ∑ k, L i k * W k j =
        (∑ k, if k = last then U i * V j else 0) +
        ∑ k, if k = i then (if i = last then 0 else -P i j) else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = last
      · subst k
        by_cases hi : i = last <;> simp [L,W,hi,Ne.symm]
      · by_cases hi : k = i
        · subst k
          simp [L,W,hk]
        · simp [L,W,hk,hi,Ne.symm]
    rw [hSplit]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hi : i = last
    · have h := hP i j (hi ▸ Fin.le_last j)
      rw [h,if_pos hi,add_zero,sub_zero]
    · simp [hi,sub_eq_add_neg]
  change (timeBlocks (fun i j => U i * V j - P i j)).det = _
  rw [← hFactor,Matrix.det_mul,hL,hW,mul_assoc]

end

end AggarwalHuang
