module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidEnergy

/-! # The total logarithmic character of the reflected trapezoid -/

noncomputable section

public section

namespace HalfSpaceKPZ.Polymer

/-- The greatest column belonging to a row of the reflected trapezoid. -/
@[expose] def grskTrapezoidRowFrontier (T m : ℤ) (i : Fin ((2*T).toNat+1)) : Fin ((2*T).toNat+1) :=
  ⟨if i.val ≤ (T-m).toNat then (2*T).toNat-i.val else min ((2*T).toNat-i.val) (T-m).toNat, by
    split_ifs
    · exact (Nat.sub_le ..).trans_lt (Nat.lt_succ_self _)
    · exact ((min_le_left ..).trans (Nat.sub_le ..)).trans_lt (Nat.lt_succ_self _)⟩

theorem mem_grskReflectedTrapezoid_iff_le_frontier {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (i j : Fin ((2*T).toNat+1)) : (i,j) ∈ grskReflectedTrapezoid m ↔ j ≤ grskTrapezoidRowFrontier T m i := by
  have hcut : ((T-m).toNat:ℤ) = T-m := Int.toNat_of_nonneg (sub_nonneg.mpr hT)
  have hlim : ((2*T).toNat:ℤ) = 2*T := Int.toNat_of_nonneg (by omega)
  have hi : i.val ≤ (2*T).toNat := Nat.le_of_lt_succ i.isLt
  change (i,j) ∈ grskReflectedTrapezoid m ↔ j.val ≤ (grskTrapezoidRowFrontier T m i).val
  simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and,grskTrapezoidRowFrontier]
  split_ifs with h
  · omega
  · rw [le_min_iff]
    omega

private theorem grskTrapezoidRowEdge_diagonal_max {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (i : Fin ((2*T).toNat+1)) (r : Fin ((2*T).toNat+1))
    (hri : r = i ∨ r = previousIndex i) (q : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1))
    (hq : q ∈ grskReflectedTrapezoid m)
    (he : grskDiagonal q = grskDiagonal (r,grskTrapezoidRowFrontier T m i)) :
    q ≤ (r,grskTrapezoidRowFrontier T m i) := by
  let j := grskTrapezoidRowFrontier T m i
  by_contra hle
  change ¬ (q.1.val ≤ r.val ∧ q.2.val ≤ j.val) at hle
  change (q.1.val:ℤ)-q.2.val = (r.val:ℤ)-j.val at he
  have h₀ : r.val < q.1.val := by omega
  have h₁ : j.val < q.2.val := by omega
  have h₂ : i ≤ q.1 := by
    rcases hri with h | h
    · exact (show i < q.1 from h ▸ h₀).le
    · have h' : r.val = i.val-1 := congrArg Fin.val h
      change i.val ≤ q.1.val
      omega
  have hmem := grskReflectedTrapezoid_downward hq (show (i,q.2) ≤ q from ⟨h₂,le_rfl⟩)
  have hle' := (mem_grskReflectedTrapezoid_iff_le_frontier hm hT i q.2).mp hmem
  exact (not_le_of_gt h₁) hle'

private theorem grskTrapezoidRowEdge_product_eq_prefixWeight {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) (i r : Fin ((2*T).toNat+1))
    (hri : r = i ∨ r = previousIndex i) :
    let j := grskTrapezoidRowFrontier T m i
    grskDiagonalProduct (grskSweep (grskReflectedTrapezoidOrder T m) W) r j (min r.val j.val+1) =
      grskPrefixWeight W r j := by
  intro j
  let p := (r,j)
  have hip : (i,j) ∈ grskReflectedTrapezoid m :=
    (mem_grskReflectedTrapezoid_iff_le_frontier hm hT i j).mpr le_rfl
  have hr : r ≤ i := by
    rcases hri with h | h
    · rw [h]
    · rw [h]
      exact Nat.sub_le ..
  have hp : p ∈ grskReflectedTrapezoid m := grskReflectedTrapezoid_downward hip ⟨hr,le_rfl⟩
  rw [← grskPrefixProduct_maximal]
  unfold grskDiagonalProduct grskPrefixProduct
  apply Finset.prod_congr rfl
  intro k hk
  have hdiag : grskDiagonal (grskDiagonalCell r j k) = grskDiagonal p :=
    grskDiagonalCell_diagonal r j (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [grskReflectedTrapezoidSweep_eq_prefix_of_diagonal_max hp hdiag
    (grskTrapezoidRowEdge_diagonal_max hm hT i r hri) W]

/-- The rectangular-prefix quotient read from a row frontier and the preceding row at the
same column. -/
@[expose] def grskTrapezoidRowType (T m : ℤ) (X : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1))
    (i : Fin ((2*T).toNat+1)) : ℝ :=
  let j := grskTrapezoidRowFrontier T m i
  grskDiagonalProduct X i j (min i.val j.val+1) /
    (if i.val = 0 then 1 else grskDiagonalProduct X (previousIndex i) j (min (previousIndex i).val j.val+1))

/-- The boundary row type is the original product of weights in that row of the ideal. -/
theorem grskTrapezoidRowType_reflectedSweep {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) (i : Fin ((2*T).toNat+1)) :
    let j := grskTrapezoidRowFrontier T m i
    grskTrapezoidRowType T m (grskSweep (grskReflectedTrapezoidOrder T m) W) i =
      ∏ c : Fin (j.val+1), (W (i,Fin.castLE j.isLt c)).val := by
  intro j
  unfold grskTrapezoidRowType
  dsimp only
  rw [grskTrapezoidRowEdge_product_eq_prefixWeight hm hT W i i (Or.inl rfl),
    grskTrapezoidRowEdge_product_eq_prefixWeight hm hT W i (previousIndex i) (Or.inr rfl)]
  change grskPrefixWeight W i j / (if i.val = 0 then 1 else grskPrefixWeight W (previousIndex i) j) = _
  rw [grskPrefixWeight_row]
  have hden : (if i.val = 0 then 1 else grskPrefixWeight W (previousIndex i) j) ≠ 0 := by
    split_ifs
    · exact one_ne_zero
    · exact (grskPrefixWeight_pos _ _ _).ne'
  rw [mul_comm, mul_div_cancel_right₀ _ hden]

/-- The total log type of the ideal from the output diagonal products on its boundary. -/
@[expose] def grskTrapezoidLogType (T m : ℤ)
    (X : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) : ℝ :=
  ∑ i, Real.log (grskTrapezoidRowType T m X i)

/-- The total log type equals the sum of the input logarithmic weights of the ideal. -/
theorem grskTrapezoidLogType_reflectedSweep {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) :
    grskTrapezoidLogType T m (grskSweep (grskReflectedTrapezoidOrder T m) W) =
      ∑ p ∈ grskReflectedTrapezoid m, Real.log (W p).val := by
  classical
  unfold grskTrapezoidLogType
  simp_rw [grskTrapezoidRowType_reflectedSweep hm hT W, Real.log_prod (fun c _ => (W _).property.ne')]
  simp only [grskReflectedTrapezoid, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  let j := grskTrapezoidRowFrontier T m i
  have hwhere (c : Fin ((2*T).toNat+1)) :
      (c ≤ j) ↔ (i.val:ℤ)+c.val ≤ 2*T ∧ ((i.val:ℤ) ≤ T-m ∨ (c.val:ℤ) ≤ T-m) :=
    (mem_grskReflectedTrapezoid_iff_le_frontier hm hT i c).symm.trans
      (by simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and])
  simp_rw [← hwhere, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  rw [Finset.subtype_univ]
  let f (c : {c : Fin ((2*T).toNat+1) // c ≤ j}) := Real.log (W (i,c.val)).val
  change (∑ c : Fin (j.val+1), Real.log (W (i,Fin.castLE j.isLt c)).val) = ∑ c, f c
  let e : Fin (j.val+1) ≃ {c : Fin ((2*T).toNat+1) // c ≤ j} :=
    { toFun := fun c => ⟨Fin.castLE j.isLt c,Nat.le_of_lt_succ c.isLt⟩
      invFun := fun c => ⟨c.val.val,Nat.lt_succ_of_le c.property⟩
      left_inv := fun c => Fin.ext rfl
      right_inv := fun c => Subtype.ext (Fin.ext rfl) }
  apply Fintype.sum_equiv e
  intro c
  rfl

end HalfSpaceKPZ.Polymer
