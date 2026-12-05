module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsZigzag

/-! # The local interaction terms in the logarithmic triangular array -/

public section

open Real

namespace HalfSpaceKPZ.Polymer

/-- Each reciprocal-energy summand becomes one exponential per incoming
edge. The origin has the separate entrance term. -/
theorem grskIncoming_expArray_div {m n : ℕ} (x : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    grskIncoming (expArray x) p.1 p.2 / (expArray x p).val =
      (if p.1.val = 0 then 0 else exp (x (previousIndex p.1,p.2)-x p))+
      (if p.2.val = 0 then 0 else exp (x (p.1,previousIndex p.2)-x p))+
      (if p.1.val = 0 ∧ p.2.val = 0 then exp (-x p) else 0) := by
  by_cases h₁ : p.1.val = 0 <;> by_cases h₂ : p.2.val = 0 <;>
    simp [grskIncoming,expArray,h₁,h₂,exp_sub,exp_neg,div_eq_mul_inv,add_mul]

/-- Changing a block can affect the energy only at a changed cell or
at a cell whose immediate predecessor was changed. -/
theorem grskEnergyOn_expArray_sub_eq_local {m n : ℕ} (D J : Finset (Fin m × Fin n))
    {x y : Fin m × Fin n → ℝ} (h : ∀ p ∉ J, x p = y p) :
    grskEnergyOn D (expArray x)-grskEnergyOn D (expArray y) =
      ∑ p ∈ D.filter (fun p ↦ p ∈ J ∨ (previousIndex p.1,p.2) ∈ J ∨ (p.1,previousIndex p.2) ∈ J),
        (grskIncoming (expArray x) p.1 p.2/(expArray x p).val-
          grskIncoming (expArray y) p.1 p.2/(expArray y p).val) := by
  classical
  unfold grskEnergyOn
  rw [← Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hp
  · rfl
  · push Not at hp
    simp only [grskIncoming_expArray_div,h p hp.1,h _ hp.2.1,h _ hp.2.2,sub_self]

private theorem grskDiagonalProduct_expArray_log {m n : ℕ} (x : Fin m × Fin n → ℝ)
    (i : Fin m) (j : Fin n) (k : ℕ) :
    log (grskDiagonalProduct (expArray x) i j k) =
      ∑ l ∈ Finset.range k, x (grskDiagonalCell i j l) := by
  change log (∏ l ∈ Finset.range k, exp (x (grskDiagonalCell i j l))) = _
  rw [← exp_sum,log_exp]

/-- At height time `2*T`, the shape character is the alternating sum
of boundary diagonal logs at total indices `2*T` and `2*T-1`. -/
theorem grskTriangle_logType_eq_frontier_logSum (T : ℕ)
    (x : (Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1)) → ℝ) :
    grskTrapezoidLogType (T:ℤ) 0 (expArray x) =
      ∑ i : Fin ((2*(T:ℤ)).toNat+1),
        let j := grskTrapezoidRowFrontier (T:ℤ) 0 i
        (∑ l ∈ Finset.range (min i.val j.val+1), x (grskDiagonalCell i j l))-
          (if i.val = 0 then 0 else ∑ l ∈ Finset.range (min (previousIndex i).val j.val+1),
            x (grskDiagonalCell (previousIndex i) j l)) := by
  unfold grskTrapezoidLogType
  apply Finset.sum_congr rfl
  intro i _
  let j := grskTrapezoidRowFrontier (T:ℤ) 0 i
  unfold grskTrapezoidRowType
  change log (grskDiagonalProduct (expArray x) i j (min i.val j.val+1) /
    (if i.val = 0 then 1 else grskDiagonalProduct (expArray x) (previousIndex i) j
      (min (previousIndex i).val j.val+1))) = _
  split_ifs with hi
  · rw [div_one,sub_zero,grskDiagonalProduct_expArray_log]
  · have h₁ : 0 < grskDiagonalProduct (expArray x) i j (min i.val j.val+1) :=
      Finset.prod_pos fun _ _ ↦ (expArray x _).property
    have h₂ : 0 < grskDiagonalProduct (expArray x) (previousIndex i) j (min (previousIndex i).val j.val+1) :=
      Finset.prod_pos fun _ _ ↦ (expArray x _).property
    rw [log_div h₁.ne' h₂.ne',grskDiagonalProduct_expArray_log,grskDiagonalProduct_expArray_log]

theorem grskTriangle_rowFrontier_val (T : ℕ) (i : Fin ((2*(T:ℤ)).toNat+1)) :
    (grskTrapezoidRowFrontier (T:ℤ) 0 i).val = 2*T-i.val := by
  have hm : (2*(T:ℤ)).toNat = 2*T := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.toNat_natCast (2*T)
  have hi := i.isLt
  simp only [grskTrapezoidRowFrontier,sub_zero,Int.toNat_natCast,hm]
  split_ifs with h
  · rfl
  · exact min_eq_left (by omega)

/-- If lower line coordinates stay fixed, the change in the shape
character is exactly an alternating sum along the two outer diagonals. -/
theorem grskTriangle_logType_sub_eq_top (T : ℕ)
    (x y : (Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1)) → ℝ)
    (h : ∀ p, p.1.val+p.2.val+2 ≤ 2*T → x p = y p) :
    grskTrapezoidLogType (T:ℤ) 0 (expArray x)-grskTrapezoidLogType (T:ℤ) 0 (expArray y) =
      ∑ i : Fin ((2*(T:ℤ)).toNat+1),
        let j := grskTrapezoidRowFrontier (T:ℤ) 0 i
        (x (i,j)-y (i,j))-(if i.val = 0 then 0 else
          x (previousIndex i,j)-y (previousIndex i,j)) := by
  have hSum (i j : Fin ((2*(T:ℤ)).toNat+1)) (hij : i.val+j.val ≤ 2*T) :
      (∑ l ∈ Finset.range (min i.val j.val+1), x (grskDiagonalCell i j l))-
        (∑ l ∈ Finset.range (min i.val j.val+1), y (grskDiagonalCell i j l)) = x (i,j)-y (i,j) := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single 0]
    · have hz : grskDiagonalCell i j 0 = (i,j) := by
        apply Prod.ext <;> apply Fin.ext <;> simp [grskDiagonalCell]
      rw [hz]
    · intro l hl hne
      rw [Finset.mem_range] at hl
      have hl' : l ≤ min i.val j.val := Nat.lt_succ_iff.mp hl
      have hmem : (grskDiagonalCell i j l).1.val+(grskDiagonalCell i j l).2.val+2 ≤ 2*T := by
        obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl'
        change (i.val-l)+(j.val-l)+2 ≤ 2*T
        omega
      rw [h _ hmem,sub_self]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
  rw [grskTriangle_logType_eq_frontier_logSum,grskTriangle_logType_eq_frontier_logSum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let j := grskTrapezoidRowFrontier (T:ℤ) 0 i
  have hij : i.val+j.val ≤ 2*T := by
    have hi := i.isLt
    have hm : (2*(T:ℤ)).toNat = 2*T := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.toNat_natCast (2*T)
    change i.val+(grskTrapezoidRowFrontier (T:ℤ) 0 i).val ≤ 2*T
    rw [grskTriangle_rowFrontier_val]
    omega
  have hPrev : (previousIndex i).val+j.val ≤ 2*T := (Nat.add_le_add_right (Nat.sub_le ..) _).trans hij
  dsimp only
  change _- (if i.val = 0 then 0 else ∑ l ∈ Finset.range (min (previousIndex i).val j.val+1),
        x (grskDiagonalCell (previousIndex i) j l)) -
    (_-(if i.val = 0 then 0 else ∑ l ∈ Finset.range (min (previousIndex i).val j.val+1),
        y (grskDiagonalCell (previousIndex i) j l))) =
      (x (i,j)-y (i,j))-(if i.val = 0 then 0 else x (previousIndex i,j)-y (previousIndex i,j))
  by_cases hi : i.val = 0
  · simp only [hi,ite_true,sub_zero]
    simpa only [hi] using hSum i j hij
  · simp only [hi,ite_false]
    rw [sub_sub_sub_comm,hSum i j hij,hSum (previousIndex i) j hPrev]

/-- Read a log shape coordinate by offset and line index, extended by
zero outside the finite index set. -/
@[expose] noncomputable def triangularLogLineValue (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (d k : ℕ) : ℝ :=
  if h : d+2*k ≤ 2*T then x (halfSpaceZigzagEquiv T ⟨(d,k),h⟩) else 0

private theorem grskLog_reflectTriangle_at_lower (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (p : GRSKTrapezoidLowerIndex (T:ℤ) 0) :
    grskTrapezoidPadLogCoordinates (T:ℤ) 0 x (grskLowerRepresentative p.val.val) = x p := by
  have hp : grskLowerRepresentative p.val.val = p.val := dite_eq_left p.val.property
  rw [hp,grskTrapezoidPadLogCoordinates,dite_eq_left p.property]

/-- The half-space weight of the incoming Gibbs terms at one staggered
line coordinate. -/
@[expose] noncomputable def halfSpaceZigzagEnergyTerm (T : ℕ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (z : HalfSpaceZigzagIndex T) : ℝ :=
  let d := z.val.1
  let k := z.val.2
  let r := (2*T-d)/2-k
  let v := triangularLogLineValue T x d k
  (if d = 0 ∧ r = 0 then exp (-v)/2 else 0)+
  (if d = 0 then 0 else exp (triangularLogLineValue T x (d-1) (k+d%2)-v))+
  (if r = 0 then 0 else exp (triangularLogLineValue T x (d+1) (k+d%2)-v))

/-- The local energy in staggered line coordinates. At the wall the two
reflected edges have the same value and the half-space coefficient is one
half. Away from the wall the outgoing parent indices come from the parity
of the spatial offset. -/
theorem grskTriangle_energyTerm_eq_zigzag (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (z : HalfSpaceZigzagIndex T) :
    let q := halfSpaceZigzagEquiv T z
    let X := grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) 0 x))
    grskSymmetricScale q.val * (grskIncoming X q.val.val.1 q.val.val.2 / (X q.val.val).val) =
      halfSpaceZigzagEnergyTerm T x z := by
  intro q X
  let d := z.val.1
  let k := z.val.2
  let r := (2*T-d)/2-k
  let v := triangularLogLineValue T x d k
  change _ = (if d = 0 ∧ r = 0 then exp (-v)/2 else 0)+
    (if d = 0 then 0 else exp (triangularLogLineValue T x (d-1) (k+d%2)-v))+
    (if r = 0 then 0 else exp (triangularLogLineValue T x (d+1) (k+d%2)-v))
  let p := q.val.val
  let Y (p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1)) :=
    grskTrapezoidPadLogCoordinates (T:ℤ) 0 x (grskLowerRepresentative p)
  have hX : X = expArray Y := rfl
  have hY (z' : HalfSpaceZigzagIndex T) :
      Y (halfSpaceZigzagEquiv T z').val.val = triangularLogLineValue T x z'.val.1 z'.val.2 := by
    have hz := z'.property
    unfold triangularLogLineValue Y
    rw [dite_eq_left hz,grskLog_reflectTriangle_at_lower]
  have hV : Y p = v := hY z
  obtain ⟨h₁,h₂⟩ := halfSpaceZigzagEquiv_cell T z
  change p.1.val = r+d at h₁
  change p.2.val = r at h₂
  have hDiag : p.1 = p.2 ↔ d = 0 := by rw [Fin.ext_iff,h₁,h₂]; omega
  obtain ⟨hL,hR⟩ := halfSpaceZigzag_incoming z
  change (0 < d → _) at hL
  change (0 < p.2.val → _) at hR
  change grskSymmetricScale q.val*(grskIncoming X p.1 p.2/(X p).val) = _
  rw [hX,grskIncoming_expArray_div,hV]
  have hLeft (hd : d ≠ 0) : Y (previousIndex p.1,p.2) = triangularLogLineValue T x (d-1) (k+d%2) := by
    obtain ⟨z',hz',hq'⟩ := hL (Nat.pos_of_ne_zero hd)
    rw [← hq',hY,hz']
  have hRight (hr : r ≠ 0) : Y (p.1,previousIndex p.2) = triangularLogLineValue T x (d+1) (k+d%2) := by
    obtain ⟨z',hz',hq'⟩ := hR (h₂ ▸ Nat.pos_of_ne_zero hr)
    rw [← hq',hY,hz']
  have hSym : grskTranspose X = X := grskTranspose_reflectLower _
  have hWall (hd : d = 0) : Y (previousIndex p.1,p.2) = Y (p.1,previousIndex p.2) := by
    have hp := hDiag.mpr hd
    have h := congrArg (fun a : PositiveWeight ↦ log a.val) (congrFun hSym (p.1,previousIndex p.2))
    change log ((X (previousIndex p.2,p.1)).val) = log ((X (p.1,previousIndex p.2)).val) at h
    rw [hX,expArray,expArray,log_exp,log_exp,← hp] at h
    rw [← hp]
    exact h
  have hScale : grskSymmetricScale q.val = if d = 0 then 1/2 else 1 := by
    change (if p.1 = p.2 then (1:ℝ)/2 else 1) = _
    simp only [hDiag]
  rw [hScale,h₁,h₂]
  by_cases hd : d = 0 <;> by_cases hr : r = 0
  · simp [hd,hr]
    ring
  · rw [hWall hd,hRight hr]
    simp [hd,hr]
    ring
  · rw [hLeft hd]
    simp [hd,hr]
  · rw [hLeft hd,hRight hr]
    simp [hd,hr]

/-- The full symmetric density's half-energy is exactly the staggered
sum with one copy of each physical edge. -/
theorem grskTriangle_energy_eq_zigzag (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) :
    grskEnergyOn (grskReflectedTrapezoid (T := (T:ℤ)) 0)
      (grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) 0 x)))/2 =
        ∑ z, halfSpaceZigzagEnergyTerm T x z := by
  let X := grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) 0 x))
  let f (p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1)) :=
    grskIncoming X p.1 p.2 / (X p).val
  have hSym (p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1)) : X p.swap = X p :=
    congrFun (grskTranspose_reflectLower _) p
  have hF (p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1)) : f p.swap = f p := by
    unfold f
    rw [hSym]
    congr 1
    unfold grskIncoming
    by_cases h₁ : p.1.val = 0 <;> by_cases h₂ : p.2.val = 0 <;> simp only [Prod.fst_swap,Prod.snd_swap,h₁,h₂,ite_true,ite_false]
    · exact congrArg Subtype.val (hSym (p.1,previousIndex p.2))
    · exact congrArg Subtype.val (hSym (previousIndex p.1,p.2))
    · rw [show X (previousIndex p.2,p.1) = X (p.1,previousIndex p.2) from hSym (p.1,previousIndex p.2),
        show X (p.2,previousIndex p.1) = X (previousIndex p.1,p.2) from hSym (previousIndex p.1,p.2),add_comm]
  change (∑ p ∈ grskReflectedTrapezoid (T := (T:ℤ)) 0, f p)/2 = _
  rw [← sum_lower_ideal_scale _ mem_grskReflectedTrapezoid_swap f hF]
  refine Fintype.sum_equiv (halfSpaceZigzagEquiv T).symm _ _ fun p ↦ ?_
  have h := grskTriangle_energyTerm_eq_zigzag T x ((halfSpaceZigzagEquiv T).symm p)
  dsimp only at h
  rw [(halfSpaceZigzagEquiv T).apply_symm_apply] at h
  exact h

/-- Changing only the top line changes none of the reciprocal-energy
terms at the lower lines. -/
theorem halfSpaceZigzagEnergyTerm_eq_of_lower_eq (T : ℕ)
    (x y : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (h : ∀ z : HalfSpaceZigzagIndex T, 0 < z.val.2 → x (halfSpaceZigzagEquiv T z) = y (halfSpaceZigzagEquiv T z))
    (z : HalfSpaceZigzagIndex T) (hz : 0 < z.val.2) :
    halfSpaceZigzagEnergyTerm T x z = halfSpaceZigzagEnergyTerm T y z := by
  have hLine (d k : ℕ) (hk : 0 < k) : triangularLogLineValue T x d k = triangularLogLineValue T y d k := by
    unfold triangularLogLineValue
    split_ifs with hk'
    · exact h ⟨(d,k),hk'⟩ hk
    · rfl
  dsimp only [halfSpaceZigzagEnergyTerm]
  rw [hLine z.val.1 z.val.2 hz,hLine (z.val.1-1) (z.val.2+z.val.1%2) (by omega),
    hLine (z.val.1+1) (z.val.2+z.val.1%2) (by omega)]

@[expose] def halfSpaceTopAt (T : ℕ) (i : Fin (2*T+1)) : HalfSpaceZigzagIndex T :=
  ⟨(i.val,0),by have := i.isLt; dsimp; omega⟩

private def halfSpaceTopEquiv (T : ℕ) : {z : HalfSpaceZigzagIndex T // z.val.2 = 0} ≃ Fin (2*T+1) where
  toFun z := ⟨z.val.val.1,by have := z.val.property; omega⟩
  invFun i := ⟨halfSpaceTopAt T i,rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext rfl z.property.symm))
  right_inv _ := rfl

/-- When the lower lines are fixed, the relative exponential energy in
the conditional density is exactly the sum over the top line. -/
theorem halfSpaceZigzag_energyDifference_eq_top (T : ℕ)
    (x y : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)
    (h : ∀ z : HalfSpaceZigzagIndex T, 0 < z.val.2 → x (halfSpaceZigzagEquiv T z) = y (halfSpaceZigzagEquiv T z)) :
    (∑ z, halfSpaceZigzagEnergyTerm T x z)-(∑ z, halfSpaceZigzagEnergyTerm T y z) =
      ∑ i : Fin (2*T+1),
        (halfSpaceZigzagEnergyTerm T x (halfSpaceTopAt T i)-halfSpaceZigzagEnergyTerm T y (halfSpaceTopAt T i)) := by
  classical
  let g (z : HalfSpaceZigzagIndex T) := halfSpaceZigzagEnergyTerm T x z-halfSpaceZigzagEnergyTerm T y z
  have hg (z : HalfSpaceZigzagIndex T) (hz : z.val.2 ≠ 0) : g z = 0 := by
    dsimp only [g]
    rw [halfSpaceZigzagEnergyTerm_eq_of_lower_eq T x y h z (Nat.pos_of_ne_zero hz),sub_self]
  rw [← Finset.sum_sub_distrib]
  change (∑ z, g z) = _
  have he : (∑ z, g z) = ∑ z ∈ Finset.univ.filter (fun z : HalfSpaceZigzagIndex T ↦ z.val.2 = 0), g z := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs with hZ
    · rfl
    · exact hg z hZ
  rw [he,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
  exact Fintype.sum_equiv (halfSpaceTopEquiv T) (fun z ↦ g z.val) (fun i ↦ g (halfSpaceTopAt T i)) fun z ↦
    congrArg g (congrArg Subtype.val ((halfSpaceTopEquiv T).left_inv z)).symm

end HalfSpaceKPZ.Polymer
