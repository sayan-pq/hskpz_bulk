module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidType

/-! # Recovering the trapezoid spectral type from alternating boundary diagonals -/

noncomputable section

public section

namespace HalfSpaceKPZ.Polymer

/-- The cells of an inclusive rectangular prefix. -/
@[expose] def grskPrefixCells (n r c : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val ≤ r ∧ p.2.val ≤ c

private def rightRayCells (n T a : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.2.val ≤ a ∧ p.1.val+p.2.val ≤ 2*T

private theorem sum_rightRayCells {n : ℕ} (T a : ℕ) (ha : a ≤ T) (f : Fin n × Fin n → ℝ) :
    (∑ p ∈ rightRayCells n T a, f p) =
      (∑ j ∈ Finset.range (a+1), ∑ p ∈ grskPrefixCells n (2*T-j) j, f p) -
        (∑ j ∈ Finset.range a, ∑ p ∈ grskPrefixCells n (2*T-j-1) j, f p) := by
  induction a with
  | zero =>
    have h : rightRayCells n T 0 = grskPrefixCells n (2*T) 0 := by
      ext p
      simp only [rightRayCells,grskPrefixCells,Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    simp [h]
  | succ a ih =>
    let A := rightRayCells n T a
    let B := grskPrefixCells n (2*T-(a+1)) (a+1)
    have hU : A ∪ B = rightRayCells n T (a+1) := by
      ext p
      simp only [A,B,rightRayCells,grskPrefixCells,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
      omega
    have hI : A ∩ B = grskPrefixCells n (2*T-a-1) a := by
      ext p
      simp only [A,B,rightRayCells,grskPrefixCells,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
      omega
    have hs := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
    rw [hU,hI,show (∑ p ∈ A, f p) = _ from ih (Nat.le_of_succ_le ha)] at hs
    rw [Finset.sum_range_succ _ (a+1),
      Finset.sum_range_succ (fun j => ∑ p ∈ grskPrefixCells n (2*T-j-1) j, f p) a]
    unfold B at hs
    linarith only [hs]

private theorem sum_grskPrefixCells_log_eq_prefixWeight {n : ℕ} (W : GRSKRectangle n n) (i j : Fin n) :
    (∑ p ∈ grskPrefixCells n i.val j.val, Real.log (W p).val) = Real.log (grskPrefixWeight W i j) := by
  classical
  have hm (p : Fin n × Fin n) : p ∈ grskPrefixCells n i.val j.val ↔ p.1.val ≤ i.val ∧ p.2.val ≤ j.val := by
    simp [grskPrefixCells]
  rw [grskPrefixWeight, Real.log_prod (fun _ _ => (Finset.prod_pos fun _ _ => (W _).property).ne')]
  simp_rw [Real.log_prod (fun _ _ => (W _).property.ne')]
  rw [← Fintype.sum_prod_type (fun p : Fin (i.val+1) × Fin (j.val+1) =>
    Real.log (W (Fin.castLE i.isLt p.1,Fin.castLE j.isLt p.2)).val)]
  rw [Finset.sum_subtype (grskPrefixCells n i.val j.val) (fun p => hm p) (fun p => Real.log (W p).val)]
  let e : {p : Fin n × Fin n // p.1.val ≤ i.val ∧ p.2.val ≤ j.val} ≃
      Fin (i.val+1) × Fin (j.val+1) :=
    { toFun := fun p => (⟨p.val.1.val,Nat.lt_succ_of_le p.property.1⟩,
        ⟨p.val.2.val,Nat.lt_succ_of_le p.property.2⟩)
      invFun := fun p => ⟨(Fin.castLE i.isLt p.1,Fin.castLE j.isLt p.2),
        Nat.le_of_lt_succ p.1.isLt,Nat.le_of_lt_succ p.2.isLt⟩
      left_inv := fun _ => Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      right_inv := fun _ => Prod.ext (Fin.ext rfl) (Fin.ext rfl) }
  apply Fintype.sum_equiv e
  intro p
  rfl

/-- The reflected ideal is a union of the lower-oriented ray prefixes and their transposes.
The intersection is exactly the square that ends at the cutoff diagonal. -/
theorem sum_reflectedTrapezoid_eq_boundary_prefix_sums (T m : ℕ) (hm : m ≤ T)
    (f : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1) → ℝ)
    (hf : ∀ p, f p.swap = f p) :
    (∑ p ∈ grskReflectedTrapezoid (m:ℤ), f p) =
      2*((∑ j ∈ Finset.range (T-m+1), ∑ p ∈ grskPrefixCells _ (2*T-j) j, f p) -
         (∑ j ∈ Finset.range (T-m), ∑ p ∈ grskPrefixCells _ (2*T-j-1) j, f p)) -
      ∑ p ∈ grskPrefixCells _ (T-m) (T-m), f p := by
  classical
  let n := (2*(T:ℤ)).toNat+1
  let A := rightRayCells n T (T-m)
  let B := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.swap ∈ A
  have hU : A ∪ B = grskReflectedTrapezoid (m:ℤ) := by
    ext p
    simp only [A,B,rightRayCells,grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_union,Prod.fst_swap,Prod.snd_swap]
    omega
  have hI : A ∩ B = grskPrefixCells n (T-m) (T-m) := by
    ext p
    simp only [A,B,rightRayCells,grskPrefixCells,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_inter,Prod.fst_swap,Prod.snd_swap]
    omega
  have hab : (∑ p ∈ B, f p) = ∑ p ∈ A, f p := by
    rw [show (∑ p ∈ A, f p) = ∑ p : Fin n × Fin n, if p ∈ A then f p else 0 from by
      rw [← Finset.sum_filter]; congr 1; ext p; simp]
    simp only [B,Finset.sum_filter]
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    intro p
    change (if p.swap ∈ A then f p else 0) = if p.swap ∈ A then f p.swap else 0
    rw [hf]
  have hs := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  rw [hU,hI,hab,show (∑ p ∈ A, f p) = _ from sum_rightRayCells T (T-m) (by omega) f] at hs
  linarith only [hs]

/-- Logarithm of the full output diagonal ending at a cell, with natural indices. -/
@[expose] def grskDiagonalLogProductAt {n : ℕ} (X : GRSKRectangle n n) (r c : ℕ) : ℝ :=
  if hr : r < n then if hc : c < n then
    Real.log (grskDiagonalProduct X ⟨r,hr⟩ ⟨c,hc⟩ (min r c+1)) else 0 else 0

private theorem grskTrapezoidPrefixSum_eq_output_diagonal {T m : ℕ}
    (W : GRSKRectangle ((2*(T:ℤ)).toNat+1) ((2*(T:ℤ)).toNat+1))
    (r c : ℕ) (hr : r < (2*(T:ℤ)).toNat+1) (hc : c < (2*(T:ℤ)).toNat+1)
    (hp : (⟨r,hr⟩,⟨c,hc⟩) ∈ @grskReflectedTrapezoid (T:ℤ) (m:ℤ))
    (hmax : ∀ q ∈ @grskReflectedTrapezoid (T:ℤ) (m:ℤ),
      grskDiagonal q = (r:ℤ)-c → q ≤ (⟨r,hr⟩,⟨c,hc⟩)) :
    (∑ p ∈ grskPrefixCells _ r c, Real.log (W p).val) =
      grskDiagonalLogProductAt (grskSweep (grskReflectedTrapezoidOrder (T:ℤ) (m:ℤ)) W) r c := by
  let i : Fin ((2*(T:ℤ)).toNat+1) := ⟨r,hr⟩
  let j : Fin ((2*(T:ℤ)).toNat+1) := ⟨c,hc⟩
  have hl := sum_grskPrefixCells_log_eq_prefixWeight W i j
  change (∑ p ∈ grskPrefixCells _ r c, Real.log (W p).val) = _ at hl
  rw [hl, ← grskPrefixProduct_maximal W i j]
  simp only [grskDiagonalLogProductAt,dite_eq_left hr,dite_eq_left hc]
  congr 1
  unfold grskPrefixProduct grskDiagonalProduct
  apply Finset.prod_congr rfl
  intro k hk
  have hdiag := grskDiagonalCell_diagonal i j (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [grskReflectedTrapezoidSweep_eq_prefix_of_diagonal_max hp hdiag hmax W]

private theorem grskTrapezoidPrefixSum_eq_near_terminal {T m : ℕ} (hm : m ≤ T)
    (W : GRSKRectangle ((2*(T:ℤ)).toNat+1) ((2*(T:ℤ)).toNat+1))
    (r c : ℕ) (h₀ : r+c ≤ 2*T) (h₁ : 2*T ≤ r+c+1) (h₂ : c ≤ T-m) :
    (∑ p ∈ grskPrefixCells _ r c, Real.log (W p).val) =
      grskDiagonalLogProductAt (grskSweep (grskReflectedTrapezoidOrder (T:ℤ) (m:ℤ)) W) r c := by
  have hr : r < (2*(T:ℤ)).toNat+1 := by omega
  have hc : c < (2*(T:ℤ)).toNat+1 := by omega
  refine grskTrapezoidPrefixSum_eq_output_diagonal W r c hr hc ?_ ?_
  · simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  · intro q hq he
    simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and] at hq
    change q.1.val ≤ r ∧ q.2.val ≤ c
    unfold grskDiagonal at he
    omega

/-- The trapezoid's total spectral type splits into the alternating antidiagonal character and
one subtraction of the main-diagonal product. -/
theorem grskTrapezoid_total_logType_eq_boundary_diagonals {T m : ℕ} (hm : m ≤ T)
    (W : GRSKRectangle ((2*(T:ℤ)).toNat+1) ((2*(T:ℤ)).toNat+1)) (hW : grskTranspose W = W) :
    let X := grskSweep (grskReflectedTrapezoidOrder (T:ℤ) (m:ℤ)) W
    grskTrapezoidLogType (T:ℤ) (m:ℤ) X =
      2*((∑ j ∈ Finset.range (T-m+1), grskDiagonalLogProductAt X (2*T-j) j) -
         (∑ j ∈ Finset.range (T-m), grskDiagonalLogProductAt X (2*T-j-1) j)) -
        grskDiagonalLogProductAt X (T-m) (T-m) := by
  intro X
  have hmo : (m:ℤ) ≤ T := by exact_mod_cast hm
  rw [grskTrapezoidLogType_reflectedSweep (Int.natCast_nonneg m) hmo W]
  have hco p : Real.log (W p.swap).val = Real.log (W p).val :=
    congrArg (fun a : PositiveWeight => Real.log a.val) (congrFun hW p)
  rw [sum_reflectedTrapezoid_eq_boundary_prefix_sums T m hm (fun p => Real.log (W p).val) hco]
  let a := T-m
  have hEven : (∑ j ∈ Finset.range (a+1), ∑ p ∈ grskPrefixCells _ (2*T-j) j, Real.log (W p).val) =
      ∑ j ∈ Finset.range (a+1), grskDiagonalLogProductAt X (2*T-j) j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact grskTrapezoidPrefixSum_eq_near_terminal hm W (2*T-j) j (by omega) (by omega) (by omega)
  have hOdd : (∑ j ∈ Finset.range a, ∑ p ∈ grskPrefixCells _ (2*T-j-1) j, Real.log (W p).val) =
      ∑ j ∈ Finset.range a, grskDiagonalLogProductAt X (2*T-j-1) j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact grskTrapezoidPrefixSum_eq_near_terminal hm W (2*T-j-1) j (by omega) (by omega) (by omega)
  have ha : a < (2*(T:ℤ)).toNat+1 := by unfold a; omega
  have hmain : (∑ p ∈ grskPrefixCells _ a a, Real.log (W p).val) = grskDiagonalLogProductAt X a a := by
    refine grskTrapezoidPrefixSum_eq_output_diagonal W a a ha ha ?_ ?_
    · simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and]
      unfold a
      omega
    · intro q hq he
      simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and] at hq
      change q.1.val ≤ a ∧ q.2.val ≤ a
      unfold grskDiagonal at he
      unfold a at *
      omega
  change 2*((∑ j ∈ Finset.range (a+1), ∑ p ∈ grskPrefixCells _ (2*T-j) j, Real.log (W p).val) -
      (∑ j ∈ Finset.range a, ∑ p ∈ grskPrefixCells _ (2*T-j-1) j, Real.log (W p).val)) -
      (∑ p ∈ grskPrefixCells _ a a, Real.log (W p).val) = _
  rw [hEven,hOdd,hmain]

end HalfSpaceKPZ.Polymer
