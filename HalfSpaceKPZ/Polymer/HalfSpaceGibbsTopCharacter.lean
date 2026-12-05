module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsBridgeDensity

/-! # The top-line restriction of the triangular shape character -/

public section

namespace HalfSpaceKPZ.Polymer

abbrev HalfSpaceTriangleCell (T : ℕ) := Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1)

/-- Reflect a log array on the independent triangle to the full triangle,
with the same padding used by the gRSK density. -/
@[expose] noncomputable def triangleReflectedLogs (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (p : HalfSpaceTriangleCell T) : ℝ :=
  grskTrapezoidPadLogCoordinates (T:ℤ) 0 x (grskLowerRepresentative p)

theorem triangleReflectedLogs_expArray (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) :
    expArray (triangleReflectedLogs T x) = grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) 0 x)) := rfl

private def triangleLowerIndex {T : ℕ} (p : HalfSpaceTriangleCell T) (h : p.1.val+p.2.val ≤ 2*T) :
    GRSKTrapezoidLowerIndex (T:ℤ) 0 :=
  ⟨grskLowerRepresentative p,by
    have hP := (mem_grskReflectedTriangle_iff p).mpr h
    unfold grskLowerRepresentative
    split_ifs
    · exact hP
    · exact (mem_grskReflectedTrapezoid_swap p).mpr hP⟩

private theorem triangleLowerIndex_coords {T : ℕ} (p : HalfSpaceTriangleCell T) (h : p.1.val+p.2.val ≤ 2*T) :
    let q := (triangleLowerIndex p h).val.val
    q.1.val = max p.1.val p.2.val ∧ q.2.val = min p.1.val p.2.val := by
  intro q
  change (grskLowerRepresentative p).val.1.val = _ ∧ (grskLowerRepresentative p).val.2.val = _
  unfold grskLowerRepresentative
  split_ifs with hp
  · have hp' : p.2.val ≤ p.1.val := hp
    exact ⟨(max_eq_left hp').symm,(min_eq_right hp').symm⟩
  · have hp' : p.1.val ≤ p.2.val := by omega
    exact ⟨(max_eq_right hp').symm,(min_eq_left hp').symm⟩

private theorem triangleReflectedLogs_eq_at_lowerIndex {T : ℕ} (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (p : HalfSpaceTriangleCell T) (h : p.1.val+p.2.val ≤ 2*T) :
    triangleReflectedLogs T x p = x (triangleLowerIndex p h) := by
  unfold triangleReflectedLogs grskTrapezoidPadLogCoordinates
  exact dite_eq_left (triangleLowerIndex p h).property

/-- The two outer diagonals of the reflected triangle carry the top
line. Every point at least two rows inward belongs to a lower line. -/
theorem triangleReflectedLogs_eq_top_of_frontier {T : ℕ} (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (p : HalfSpaceTriangleCell T) (h : p.1.val+p.2.val ≤ 2*T) (hOut : 2*T ≤ p.1.val+p.2.val+1) :
    triangleReflectedLogs T x p = triangularLogLineValue T x
      (max p.1.val p.2.val-min p.1.val p.2.val) 0 := by
  let q := triangleLowerIndex p h
  let z := (halfSpaceZigzagEquiv T).symm q
  have he : halfSpaceZigzagEquiv T z = q := (halfSpaceZigzagEquiv T).apply_symm_apply q
  have hZ := z.property
  obtain ⟨h₁,h₂⟩ := halfSpaceZigzagEquiv_cell T z
  rw [he] at h₁ h₂
  obtain ⟨hMax,hMin⟩ := triangleLowerIndex_coords p h
  change q.val.val.1.val = _ at hMax
  change q.val.val.2.val = _ at hMin
  have hSum : max p.1.val p.2.val+min p.1.val p.2.val = p.1.val+p.2.val := by omega
  have hRank : z.val.2 = 0 := by omega
  have hOffset : z.val.1 = max p.1.val p.2.val-min p.1.val p.2.val := by omega
  rw [triangleReflectedLogs_eq_at_lowerIndex x p h,← hOffset,← hRank,triangularLogLineValue,dite_eq_left hZ,he]

theorem triangleReflectedLogs_eq_of_lower_eq {T : ℕ}
    (x y : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (h : ∀ z : HalfSpaceZigzagIndex T, 0 < z.val.2 → x (halfSpaceZigzagEquiv T z) = y (halfSpaceZigzagEquiv T z))
    (p : HalfSpaceTriangleCell T) (hp : p.1.val+p.2.val+2 ≤ 2*T) :
    triangleReflectedLogs T x p = triangleReflectedLogs T y p := by
  have hP : p.1.val+p.2.val ≤ 2*T := by omega
  let q := triangleLowerIndex p hP
  let z := (halfSpaceZigzagEquiv T).symm q
  have he : halfSpaceZigzagEquiv T z = q := (halfSpaceZigzagEquiv T).apply_symm_apply q
  obtain ⟨h₁,h₂⟩ := halfSpaceZigzagEquiv_cell T z
  rw [he] at h₁ h₂
  obtain ⟨hMax,hMin⟩ := triangleLowerIndex_coords p hP
  change q.val.val.1.val = _ at hMax
  change q.val.val.2.val = _ at hMin
  have hSum : max p.1.val p.2.val+min p.1.val p.2.val = p.1.val+p.2.val := by omega
  have hRank : 0 < z.val.2 := by
    have := z.property
    omega
  rw [triangleReflectedLogs_eq_at_lowerIndex x p hP,triangleReflectedLogs_eq_at_lowerIndex y p hP]
  simpa only [he] using h z hRank

private def frontierOffset (n i : ℕ) : ℕ := max i (n-i)-min i (n-i)

private theorem sum_evenFrontier (T : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (2*T+1), f (frontierOffset (2*T) i)) =
      f 0+2*(∑ i ∈ Finset.range T, f (2*(i+1))) := by
  rw [show 2*T+1 = T+(T+1) by omega,Finset.sum_range_add]
  have hL : (∑ i ∈ Finset.range T, f (frontierOffset (2*T) i)) =
      ∑ i ∈ Finset.range T, f (2*(i+1)) := by
    rw [← Finset.sum_range_reflect (fun i ↦ f (frontierOffset (2*T) i)) T]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    unfold frontierOffset
    rw [max_eq_right (by omega),min_eq_left (by omega)]
    congr 1
    omega
  have hR : (∑ i ∈ Finset.range (T+1), f (frontierOffset (2*T) (T+i))) =
      f 0+(∑ i ∈ Finset.range T, f (2*(i+1))) := by
    rw [Finset.sum_range_succ']
    have h0 : frontierOffset (2*T) (T+0) = 0 := by unfold frontierOffset; omega
    rw [h0,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    unfold frontierOffset
    rw [max_eq_left (by omega),min_eq_right (by omega)]
    congr 1
    omega
  rw [hL,hR]
  ring

private theorem sum_oddFrontier (T : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (2*T), f (frontierOffset (2*T-1) i)) =
      2*(∑ i ∈ Finset.range T, f (2*i+1)) := by
  conv_lhs => rw [show 2*T = T+T by omega,Finset.sum_range_add]
  have hL : (∑ i ∈ Finset.range T, f (frontierOffset (2*T-1) i)) =
      ∑ i ∈ Finset.range T, f (2*i+1) := by
    rw [← Finset.sum_range_reflect (fun i ↦ f (frontierOffset (2*T-1) i)) T]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    unfold frontierOffset
    rw [max_eq_right (by omega),min_eq_left (by omega)]
    congr 1
    omega
  have hR : (∑ i ∈ Finset.range T, f (frontierOffset (2*T-1) (T+i))) =
      ∑ i ∈ Finset.range T, f (2*i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    unfold frontierOffset
    rw [max_eq_left (by omega),min_eq_right (by omega)]
    congr 1
    omega
  rw [← two_mul T,hL,hR,two_mul]

private theorem sum_zigzagSign_pairs (T : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (2*T), zigzagSign i*f i) =
      ∑ i ∈ Finset.range T, (f (2*i)-f (2*i+1)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2*(T+1) = (2*T+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ]
    simp [zigzagSign,show (2*T)%2 = 0 by omega]
    ring

/-- With the lower lines and the two top endpoints fixed, the reflected
shape character changes by twice the signed sum of the top heights. -/
theorem grskTriangle_logType_difference_fixedEndpoints (T : ℕ)
    (x y : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (hLower : ∀ z : HalfSpaceZigzagIndex T, 0 < z.val.2 →
      x (halfSpaceZigzagEquiv T z) = y (halfSpaceZigzagEquiv T z))
    (hWall : triangularLogLineValue T x 0 0 = triangularLogLineValue T y 0 0)
    (hTip : triangularLogLineValue T x (2*T) 0 = triangularLogLineValue T y (2*T) 0) :
    grskTrapezoidLogType (T:ℤ) 0 (expArray (triangleReflectedLogs T x))-
      grskTrapezoidLogType (T:ℤ) 0 (expArray (triangleReflectedLogs T y)) =
      2*(∑ i ∈ Finset.range (2*T), zigzagSign i*(triangularLogLineValue T x i 0-
        triangularLogLineValue T y i 0)) := by
  let f (d : ℕ) := triangularLogLineValue T x d 0-triangularLogLineValue T y d 0
  have hSize : (2*(T:ℤ)).toNat = 2*T := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.toNat_natCast (2*T)
  rw [grskTriangle_logType_sub_eq_top T _ _ (triangleReflectedLogs_eq_of_lower_eq x y hLower)]
  have hRow (i : Fin ((2*(T:ℤ)).toNat+1)) :
      let j := grskTrapezoidRowFrontier (T:ℤ) 0 i
      (triangleReflectedLogs T x (i,j)-triangleReflectedLogs T y (i,j))-
          (if i.val = 0 then 0 else triangleReflectedLogs T x (previousIndex i,j)-
            triangleReflectedLogs T y (previousIndex i,j)) =
        f (frontierOffset (2*T) i.val) - (if i.val = 0 then 0 else
          f (frontierOffset (2*T-1) (i.val-1))) := by
    intro j
    have hj : j.val = 2*T-i.val := grskTriangle_rowFrontier_val T i
    have hi : i.val < 2*T+1 := i.isLt.trans_eq (congrArg (·+1) hSize)
    have hOut (p : HalfSpaceTriangleCell T) (hp : p.1.val+p.2.val ≤ 2*T)
        (hp' : 2*T ≤ p.1.val+p.2.val+1) :
        triangleReflectedLogs T x p-triangleReflectedLogs T y p =
          f (max p.1.val p.2.val-min p.1.val p.2.val) := by
      rw [triangleReflectedLogs_eq_top_of_frontier x p hp hp',
        triangleReflectedLogs_eq_top_of_frontier y p hp hp']
    rw [hOut (i,j) (by change i.val+j.val ≤ _; omega) (by change _ ≤ i.val+j.val+1; omega)]
    change f (max i.val j.val-min i.val j.val) - _ = _
    rw [hj]
    change f (frontierOffset (2*T) i.val) - _ = _
    by_cases hz : i.val = 0
    · simp only [hz,ite_true]
    · have hPrev : (previousIndex i).val = i.val-1 := rfl
      rw [ite_eq_right hz,ite_eq_right hz,hOut (previousIndex i,j)
        (by change (previousIndex i).val+j.val ≤ _; omega)
        (by change _ ≤ (previousIndex i).val+j.val+1; omega)]
      have hDiff : j.val = (2*T-1)-(i.val-1) := by omega
      change _-f (max (previousIndex i).val j.val-min (previousIndex i).val j.val) = _
      rw [hPrev,hDiff]
      rfl
  simp_rw [hRow]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (frontierOffset (2*T) i)-
    (if i = 0 then 0 else f (frontierOffset (2*T-1) (i-1)))),hSize,Finset.sum_sub_distrib,
    sum_evenFrontier,Finset.sum_range_succ' (fun i ↦ if i = 0 then 0 else
      f (frontierOffset (2*T-1) (i-1)))]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,add_zero]
  rw [sum_oddFrontier]
  change f 0+2*(∑ i ∈ Finset.range T, f (2*(i+1)))-2*(∑ i ∈ Finset.range T, f (2*i+1)) =
    2*(∑ i ∈ Finset.range (2*T), zigzagSign i*f i)
  have hEven : (∑ i ∈ Finset.range T, f (2*(i+1))) = ∑ i ∈ Finset.range T, f (2*i) := by
    have h := Finset.sum_range_succ' (fun i ↦ f (2*i)) T
    rw [Finset.sum_range_succ] at h
    have h0 : f 0 = 0 := sub_eq_zero.mpr hWall
    have hT : f (2*T) = 0 := sub_eq_zero.mpr hTip
    simpa [h0,hT] using h.symm
  rw [hEven,show f 0 = 0 from sub_eq_zero.mpr hWall,sum_zigzagSign_pairs]
  rw [Finset.sum_sub_distrib (f := fun i ↦ f (2*i)) (g := fun i ↦ f (2*i+1))]
  ring

/-- The boundary character is fixed by the lower lines and the wall
endpoint of the top line. -/
theorem grskTriangle_alternatingLog_eq_fixedWall (T : ℕ)
    (x y : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (hLower : ∀ z : HalfSpaceZigzagIndex T, 0 < z.val.2 →
      x (halfSpaceZigzagEquiv T z) = y (halfSpaceZigzagEquiv T z))
    (hWall : triangularLogLineValue T x 0 0 = triangularLogLineValue T y 0 0) :
    let j := grskReflectedTrapezoidLastDiagonal (T := (T:ℤ)) (m := 0) le_rfl (Int.natCast_nonneg T)
    grskAlternatingLog (expArray (triangleReflectedLogs T x)) j =
      grskAlternatingLog (expArray (triangleReflectedLogs T y)) j := by
  intro j
  have hj : j.val = T := by simp [j,grskReflectedTrapezoidLastDiagonal]
  unfold grskAlternatingLog
  apply Finset.sum_congr rfl
  intro r hrMem
  simp only [expArray,Real.log_exp]
  by_cases hr : r = 0
  · subst r
    have hCell : grskDiagonalCell j j 0 = (j,j) := by
      apply Prod.ext <;> apply Fin.ext <;> simp [grskDiagonalCell]
    rw [hCell,triangleReflectedLogs_eq_top_of_frontier x (j,j)
        (by change j.val+j.val ≤ _; omega) (by change _ ≤ j.val+j.val+1; omega),
      triangleReflectedLogs_eq_top_of_frontier y (j,j)
        (by change j.val+j.val ≤ _; omega) (by change _ ≤ j.val+j.val+1; omega)]
    simpa only [Prod.fst,Prod.snd,max_self,min_self,Nat.sub_self] using congrArg ((-1 : ℝ)^0 * ·) hWall
  · rw [Finset.mem_range] at hrMem
    rw [triangleReflectedLogs_eq_of_lower_eq x y hLower (grskDiagonalCell j j r)
      (by change (j.val-r)+(j.val-r)+2 ≤ _; omega)]

end HalfSpaceKPZ.Polymer
