module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidGeometry
public import HalfSpaceKPZ.Polymer.GeometricRSKEnergy

/-! # The reciprocal energy and diagonal type of reflected trapezoid outputs -/

noncomputable section

public section

namespace HalfSpaceKPZ.Polymer

private theorem grskEnergyOn_orderIdeal_aux {n : ℕ} (D : Finset (Fin n × Fin n))
    (hD : ∀ ⦃p q⦄, p ∈ D → q ≤ p → q ∈ D) (W : GRSKRectangle n n)
    (A L : List (Fin n × Fin n))
    (horder : (A ++ L).Pairwise (fun q p => ¬ p ≤ q)) (hcover : (A ++ L).toFinset = D) :
    grskEnergyOn D (grskSweep (A ++ L) W) = grskEnergyOn A.toFinset (grskSweep A W) +
      ∑ p ∈ L.toFinset, 1/(W p).val := by
  induction L generalizing A with
  | nil => simp only [List.append_nil] at hcover ⊢; simp [hcover]
  | cons p L ih =>
    have hA (q : Fin n × Fin n) (hq : q ∈ A.toFinset) : ¬ p ≤ q :=
      (List.pairwise_append.mp horder).2.2 q (List.mem_toFinset.mp hq) p (List.mem_cons_self ..)
    have hp : p ∈ D := by
      rw [← hcover,List.mem_toFinset,List.mem_append]
      exact Or.inr (List.mem_cons_self ..)
    have hprev (q : Fin n × Fin n) (hq : q ≤ p) (hne : q ≠ p) : q ∈ A.toFinset := by
      have hmem := hD hp hq
      rw [← hcover,List.mem_toFinset,List.mem_append,List.mem_cons] at hmem
      rcases hmem with h | h | h
      · exact List.mem_toFinset.mpr h
      · exact (hne h).elim
      · exact ((List.pairwise_cons.mp (List.pairwise_append.mp horder).2.1).1 q h hq).elim
    have hpL : p ∉ L.toFinset := fun h =>
      (List.pairwise_cons.mp (List.pairwise_append.mp horder).2.1).1 p (List.mem_toFinset.mp h) le_rfl
    have hinput := grskSweep_of_outside A p (fun q hq => hA q (List.mem_toFinset.mpr hq)) W
    have hstep := grskEnergyOn_insert (grskSweep A W) A.toFinset p.1 p.2 hA hprev
    change grskEnergyOn (insert p A.toFinset) (grskInsert p.1 p.2 (grskSweep A W)) = _ at hstep
    rw [hinput] at hstep
    have hAL : A ++ p :: L = (A ++ [p]) ++ L := by simp
    rw [hAL, ih _ (hAL ▸ horder) (hAL ▸ hcover)]
    have hset : (A ++ [p]).toFinset = insert p A.toFinset := by ext q; simp [eq_comm]
    have hsweep : grskSweep (A ++ [p]) W = grskInsert p.1 p.2 (grskSweep A W) := by
      simp only [grskSweep,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [hset,hsweep,hstep,List.toFinset_cons,Finset.sum_insert hpL,add_assoc]

/-- The full incoming reciprocal energy on the reflected trapezoid equals the sum of the
reciprocal input weights over its cells. -/
theorem grskEnergyOn_reflectedTrapezoidSweep (T m : ℤ)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) :
    grskEnergyOn (grskReflectedTrapezoid m) (grskSweep (grskReflectedTrapezoidOrder T m) W) =
      ∑ p ∈ grskReflectedTrapezoid m, 1/(W p).val := by
  let D := @grskReflectedTrapezoid T m
  let L := grskReflectedTrapezoidOrder T m
  have hcover : L.toFinset = D := by
    ext p
    exact List.mem_toFinset.trans (mem_grskReflectedTrapezoidOrder p)
  have hh := grskEnergyOn_orderIdeal_aux D (fun _ _ => grskReflectedTrapezoid_downward) W [] L
    (by simpa only [List.nil_append] using pairwise_grskReflectedTrapezoidOrder T m)
    (by simpa only [List.nil_append] using hcover)
  simpa only [List.nil_append,List.toFinset_nil,grskEnergyOn,Finset.sum_empty,zero_add,hcover] using hh

/-- The last diagonal cell of a nonempty reflected trapezoid with cutoff `0 ≤ m ≤ T`. -/
@[expose] def grskReflectedTrapezoidLastDiagonal {T m : ℤ} (hm : 0 ≤ m) (_hT : m ≤ T) :
    Fin ((2*T).toNat+1) :=
  ⟨(T-m).toNat, by omega⟩

/-- The output on a maximal diagonal agrees with the corresponding rectangular prefix. -/
theorem grskReflectedTrapezoidSweep_eq_prefix_of_diagonal_max {T m : ℤ}
    {p a : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)}
    (hp : p ∈ grskReflectedTrapezoid m) (ha : grskDiagonal a = grskDiagonal p)
    (hm : ∀ q ∈ grskReflectedTrapezoid m, grskDiagonal q = grskDiagonal p → q ≤ p)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) :
    grskSweep (grskReflectedTrapezoidOrder T m) W a = grskPrefix W p a := by
  have hfilter : (grskReflectedTrapezoidOrder T m).filter (fun q => decide (q ≤ p)) =
      (grskRowMajor _ _).filter (fun q => decide (q ≤ p)) := by
    unfold grskReflectedTrapezoidOrder
    rw [List.filter_filter]
    apply List.filter_congr
    intro q _
    by_cases h : q ≤ p
    · have hmem := grskReflectedTrapezoid_downward hp h
      simp [h,hmem]
    · simp [h]
  have hdelete q (hq : q ∈ grskReflectedTrapezoidOrder T m) (hqp : ¬ q ≤ p)
      (he : grskDiagonal q = grskDiagonal p) : False :=
    hqp (hm q ((mem_grskReflectedTrapezoidOrder q).mp hq) he)
  rw [grskSweep_filter_prefix _ (pairwise_grskReflectedTrapezoidOrder T m) p a ha hdelete W, hfilter]
  rfl

/-- The diagonal type on the reflected ideal equals the type of the last square prefix.
The input sum includes every diagonal cell in the ideal. -/
theorem grskAlternatingLog_reflectedTrapezoidSweep {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) (hW : grskTranspose W = W) :
    let i := grskReflectedTrapezoidLastDiagonal hm hT
    grskAlternatingLog (grskSweep (grskReflectedTrapezoidOrder T m) W) i =
      (∑ r : Fin (i.val+1), Real.log (W (Fin.castLE i.isLt r,Fin.castLE i.isLt r)).val) +
        2 * (((i.val+1)/2 : ℕ) : ℝ) * Real.log 2 := by
  intro i
  have hi : (i.val:ℤ) = T-m := Int.toNat_of_nonneg (by omega)
  let p := (i,i)
  have hp : p ∈ grskReflectedTrapezoid m := by
    simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and,p,hi]
    omega
  rw [← grskAlternatingLog_prefix_eq_inputDiagonal W hW i]
  unfold grskAlternatingLog
  apply Finset.sum_congr rfl
  intro r hr
  have hdiag : grskDiagonal (grskDiagonalCell i i r) = grskDiagonal p := by
    apply grskDiagonalCell_diagonal
    have hr' := Finset.mem_range.mp hr
    omega
  have hmax (q : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1))
      (hq : q ∈ grskReflectedTrapezoid m) (he : grskDiagonal q = grskDiagonal p) : q ≤ p := by
    simp only [grskReflectedTrapezoid, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    change q.1.val ≤ i.val ∧ q.2.val ≤ i.val
    simp only [grskDiagonal,p] at he
    omega
  rw [grskReflectedTrapezoidSweep_eq_prefix_of_diagonal_max hp hdiag hmax W]

end HalfSpaceKPZ.Polymer
