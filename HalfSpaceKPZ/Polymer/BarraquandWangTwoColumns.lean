module

public import HalfSpaceKPZ.Polymer.BarraquandWangFiniteArrays
public import HalfSpaceKPZ.Polymer.PolymerAnchorStrip

/-! # The two-column specialization of the Barraquand–Wang identity -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

private theorem partition_rowFromOrigin (w : Site → ℝ) (n : ℕ) :
    partition w (0,0) (n,0) = ∏ i ∈ Finset.range (n+1), w (i,0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partition_eq_last_step w (by simp [time]),Finset.prod_range_succ]
    have hz : partition w (0,0) ((n:ℤ)+1, -1) = 0 :=
      partition_eq_zero_of_not_le w (by norm_num)
    push_cast
    rw [hz,zero_add,add_sub_cancel_right,ih,mul_comm]

/-- In a two-row rectangle, sum over the unique vertical step of the path. -/
theorem partition_twoRowsFromOrigin (w : Site → ℝ) (n : ℕ) :
    partition w (0,0) (n,1) = ∑ r ∈ Finset.range (n+1),
      (∏ i ∈ Finset.range (r+1), w (i,0)) * (∏ j ∈ Finset.range (n+1-r), w ((r:ℤ)+j,1)) := by
  induction n with
  | zero =>
    rw [partition_eq_last_step w (by norm_num [time])]
    have hz : partition w (0,0) (-1,1) = 0 := partition_eq_zero_of_not_le w (by norm_num)
    change w (0,1) * (partition w (0,0) (0,0)+partition w (0,0) (-1,1)) = _
    rw [hz,add_zero]
    simp [mul_comm]
  | succ n ih =>
    rw [partition_eq_last_step w (by simp [time]; omega)]
    push_cast
    rw [add_sub_cancel_right,ih,
      show partition w (0,0) ((n:ℤ)+1,0) = ∏ i ∈ Finset.range (n+1+1), w (i,0) from by
        exact_mod_cast partition_rowFromOrigin w (n+1)]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [mul_add, Finset.mul_sum]
    have hlast : n+1+1-(n+1) = 1 := by omega
    rw [hlast, Finset.prod_range_one]
    simp only [Nat.cast_succ, Nat.cast_zero, add_zero]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro r hr
      have he : n+1+1-r = (n+1-r)+1 := by have h := Finset.mem_range.mp hr; omega
      rw [he, Finset.prod_range_succ (fun j : ℕ => w ((r:ℤ)+j,1)) (n+1-r)]
      have hidx : (r:ℤ)+((n+1-r:ℕ):ℤ) = (n:ℤ)+1 := by
        have h := Finset.mem_range.mp hr
        omega
      rw [hidx]
      ring
    · ring

private def twoColumnToTrapezoid (T : ℤ) (v : Site) : Site :=
  if v.1 = 0 then
    if v.2 = 0 then (0,0) else (v.2+1,0)
  else if v.2 = 2*T-1 then (1,0) else (v.2+1,1)

private def trapezoidToTwoColumn (T : ℤ) (v : Site) : Site :=
  if v.2 = 0 then
    if v.1 = 0 then (0,0) else if v.1 = 1 then (1,2*T-1) else (0,v.1-1)
  else (1,v.1-1)

/-- A law-preserving reindexing specific to width two. -/
noncomputable def wallTailTwoColumnEquivTrapezoid {T : ℤ} (hT : 1 ≤ T) :
    wallTailRectangle T (T-1) ≃ wallTailTrapezoid T (T-1) where
  toFun v := ⟨twoColumnToTrapezoid T v.val, by
    have hv := v.property
    simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc] at hv
    rw [mem_wallTailTrapezoid]
    unfold twoColumnToTrapezoid
    split_ifs <;> omega⟩
  invFun v := ⟨trapezoidToTwoColumn T v.val, by
    have hv := (mem_wallTailTrapezoid T (T-1) v.val).mp v.property
    unfold trapezoidToTwoColumn
    simp only [wallTailRectangle,Finset.mem_product,Finset.mem_Icc]
    split_ifs <;> omega⟩
  left_inv v := by
    apply Subtype.val_injective
    change trapezoidToTwoColumn T (twoColumnToTrapezoid T v.val) = v.val
    have hv := v.property
    simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc] at hv
    unfold trapezoidToTwoColumn twoColumnToTrapezoid
    apply Prod.ext <;> split_ifs <;> omega
  right_inv v := by
    apply Subtype.val_injective
    change twoColumnToTrapezoid T (trapezoidToTwoColumn T v.val) = v.val
    have hv := (mem_wallTailTrapezoid T (T-1) v.val).mp v.property
    unfold trapezoidToTwoColumn twoColumnToTrapezoid
    apply Prod.ext <;> split_ifs <;> omega

theorem wallTailTwoColumnEquivTrapezoid_bottom_iff {T : ℤ} (hT : 1 ≤ T)
    (v : wallTailRectangle T (T-1)) :
    v.val.2 = 0 ↔ (wallTailTwoColumnEquivTrapezoid hT v).val.1 = (wallTailTwoColumnEquivTrapezoid hT v).val.2 := by
  have hv := v.property
  simp only [wallTailRectangle,Finset.mem_product,Finset.mem_Icc] at hv
  change v.val.2 = 0 ↔ (twoColumnToTrapezoid T v.val).1 = (twoColumnToTrapezoid T v.val).2
  unfold twoColumnToTrapezoid
  split_ifs <;> omega

/-- The width-two reindexing respects the product inverse-gamma law. -/
theorem map_wallTailTrapezoidLaw_twoColumns_reindex {T : ℤ} (hT : 1 ≤ T)
    {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    (wallTailTrapezoidLaw T (T-1) θ a).map (fun w v => w (wallTailTwoColumnEquivTrapezoid hT v)) =
      wallTailRectangleLaw T (T-1) θ a := by
  let V (v : wallTailTrapezoid T (T-1)) := inverseGammaMeasure (if v.val.1 = v.val.2 then a else 2*θ)
  let _ (v : wallTailTrapezoid T (T-1)) : IsProbabilityMeasure (V v) :=
    isProbabilityMeasure_inverseGammaMeasure (by split_ifs <;> positivity)
  let e := wallTailTwoColumnEquivTrapezoid hT
  change (Measure.pi V).map (fun w v => w (e v)) = _
  rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj e.injective, Measure.infinitePi_eq_pi]
  unfold wallTailRectangleLaw
  congr 1
  funext v
  simp only [V,e,← wallTailTwoColumnEquivTrapezoid_bottom_iff hT v]

private theorem partition_twoColumn_to_trapezoid {T : ℤ} (hT : 1 ≤ T) (w : Site → ℝ)
    (hz : w (0,1) = 0) :
    partition (fun v => w (twoColumnToTrapezoid T v)) (0,0) (1,2*T-1) =
      partition w (0,0) (2*T,0) + partition w (0,0) (2*T-1,1) := by
  let L := (2*T-1).toNat
  have hL : (L:ℤ) = 2*T-1 := Int.toNat_of_nonneg (by omega)
  have hL' : ((L+1:ℕ):ℤ) = 2*T := by push_cast; omega
  have hswap := partition_swap_weights (fun v => w (twoColumnToTrapezoid T v)) (0,0) (1,(L:ℤ))
  change partition (fun v => w (twoColumnToTrapezoid T v.swap)) (0,0) (L,1) =
    partition (fun v => w (twoColumnToTrapezoid T v)) (0,0) (1,L) at hswap
  rw [← hL, ← hL', ← hswap, partition_twoRowsFromOrigin, partition_rowFromOrigin, partition_twoRowsFromOrigin]
  let A (i : ℕ) := w (i,0)
  let B (i : ℕ) := w (i,1)
  let C (i : ℕ) := w (twoColumnToTrapezoid T (0,i))
  let D (i : ℕ) := w (twoColumnToTrapezoid T (1,i))
  change (∑ r ∈ Finset.range (L+1), (∏ i ∈ Finset.range (r+1), C i) *
      (∏ j ∈ Finset.range (L+1-r), w (twoColumnToTrapezoid T (1,(r:ℤ)+j)))) =
    (∏ i ∈ Finset.range (L+1+1), A i) +
      ∑ r ∈ Finset.range (L+1), (∏ i ∈ Finset.range (r+1), A i) *
        (∏ j ∈ Finset.range (L+1-r), w ((r:ℤ)+j,1))
  simp_rw [← Nat.cast_add]
  change (∑ r ∈ Finset.range (L+1), (∏ i ∈ Finset.range (r+1), C i) *
      (∏ j ∈ Finset.range (L+1-r), D (r+j))) =
    (∏ i ∈ Finset.range (L+1+1), A i) +
      ∑ r ∈ Finset.range (L+1), (∏ i ∈ Finset.range (r+1), A i) *
        (∏ j ∈ Finset.range (L+1-r), B (r+j))
  have hpre (r : ℕ) : (∏ i ∈ Finset.range (r+1), C i) =
      (∏ i ∈ Finset.range r, A (i+2)) * A 0 := by
    rw [Finset.prod_range_succ']
    have h0 : C 0 = A 0 := by simp [C,A,twoColumnToTrapezoid]
    rw [h0]
    congr 1
  have hprev (r : ℕ) : (∏ i ∈ Finset.range (r+1+1), A i) =
      (∏ i ∈ Finset.range r, A (i+2))*A 1*A 0 := by
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
  have hpost (r : ℕ) (hr : r ≤ L) : (∏ j ∈ Finset.range (L+1-r), D (r+j)) =
      (∏ j ∈ Finset.range (L-r), B (r+1+j))*A 1 := by
    rw [show L+1-r = (L-r)+1 by omega, Finset.prod_range_succ, show r+(L-r)=L by omega]
    have hlast : D L = A 1 := by simp [D,A,twoColumnToTrapezoid,hL]
    rw [hlast]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : ((r+j:ℕ):ℤ) ≠ 2*T-1 := by push_cast; omega
    simp only [D,B,twoColumnToTrapezoid,one_ne_zero,ite_false,he]
    push_cast
    congr 2
    ring
  have hterm (r : ℕ) (hr : r ≤ L) : (∏ i ∈ Finset.range (r+1), C i) *
      (∏ j ∈ Finset.range (L+1-r), D (r+j)) =
      (∏ i ∈ Finset.range (r+1+1), A i) * (∏ j ∈ Finset.range (L-r), B (r+1+j)) := by
    rw [hpre r,hpost r hr,hprev r]
    ring
  have hzero : (∏ j ∈ Finset.range (L+1-0), B (0+j)) = 0 := by
    apply Finset.prod_eq_zero (i := 0) (by simp)
    exact hz
  conv_rhs => rw [Finset.sum_range_succ',hzero,mul_zero,add_zero]
  rw [Finset.sum_range_succ]
  have hlast := hterm L le_rfl
  simp only [Nat.sub_self,Finset.range_zero,Finset.prod_empty,mul_one] at hlast
  rw [hlast,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [hterm r (Finset.mem_range.mp hr).le,show L+1-(r+1)=L-r by omega]

/-- For `m=T−1`, the reindexing takes the two-path-family observable to the rectangle
partition, including all `2T` possible positions of its step across the two columns. -/
theorem wallTailRectangleObservable_twoColumns_reindex {T : ℤ} (hT : 1 ≤ T)
    (w : wallTailTrapezoid T (T-1) → ℝ) :
    wallTailRectangleObservable T (T-1) (fun v => w (wallTailTwoColumnEquivTrapezoid hT v)) =
      wallTailTrapezoidObservable T (T-1) w := by
  let W := extendFiniteWeights (wallTailTrapezoid T (T-1)) w
  let e := wallTailTwoColumnEquivTrapezoid hT
  have hR : (fun v => w (e v)) = fun (v : wallTailRectangle T (T-1)) => W (twoColumnToTrapezoid T v.val) := by
    funext v
    change w (e v) = W (e v).val
    unfold W
    rw [extendFiniteWeights,dite_eq_left (e v).property]
  have hzero : W (0,1) = 0 := by
    have hmem : (0,1) ∉ wallTailTrapezoid T (T-1) := by
      rw [mem_wallTailTrapezoid]; omega
    exact dite_eq_right hmem
  rw [hR,wallTailRectangleObservable_restrict T (T-1) (fun v => W (twoColumnToTrapezoid T v))]
  have he₁ : T-(T-1) = 1 := by omega
  have he₂ : T+(T-1) = 2*T-1 := by omega
  rw [he₁,he₂,partition_twoColumn_to_trapezoid hT W hzero]
  have hcuts : Finset.Icc (T-1) T = {T-1,T} := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  unfold wallTailTrapezoidObservable
  rw [hcuts,Finset.sum_insert (by simp),Finset.sum_singleton]
  change partition W (0,0) (2*T,0) + partition W (0,0) (2*T-1,1) =
    partition W (0,0) (T+(T-1),T-(T-1)) + partition W (0,0) (T+T,T-T)
  rw [he₁,he₂,sub_self,two_mul,add_comm]

/-- The full distributional Barraquand–Wang identity for a rectangle of width two. -/
theorem map_wallTailTrapezoidLaw_eq_rectangle_twoColumns {T : ℤ} (hT : 1 ≤ T)
    {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    (wallTailTrapezoidLaw T (T-1) θ a).map (wallTailTrapezoidObservable T (T-1)) =
      (wallTailRectangleLaw T (T-1) θ a).map (wallTailRectangleObservable T (T-1)) := by
  let e := wallTailTwoColumnEquivTrapezoid hT
  let f (w : wallTailTrapezoid T (T-1) → ℝ) (v : wallTailRectangle T (T-1)) := w (e v)
  have mf : Measurable f := Measurable.of_eval fun v => measurable_pi_apply (e v)
  have he := map_wallTailTrapezoidLaw_twoColumns_reindex hT hθ ha
  change (wallTailTrapezoidLaw T (T-1) θ a).map f = _ at he
  rw [← he,Measure.map_map (measurable_wallTailRectangleObservable _ _) mf]
  congr 1
  funext w
  exact (wallTailRectangleObservable_twoColumns_reindex hT w).symm

/-- The exact raw Robin and exceptional-row environment laws at an aligned cutoff of width two. -/
theorem raw_map_eq_wallTailTwoColumns {N : ℕ} {α t x : ℝ}
    (ha : 1 ≤ latticeTheta N+α) (hT : 1 ≤ ⌊t*(N:ℝ)/2⌋)
    (hm : ⌊x*Real.sqrt (N:ℝ)/2⌋ = ⌊t*(N:ℝ)/2⌋-1) :
    (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N α t x) =
      ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
        (unnormalizedExceptionalWallRectangle N t x) := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hα : 0 < latticeTheta N+α := zero_lt_one.trans_le ha
  rw [map_unnormalizedRobinWallTailSum_eq_trapezoid hα t x,
    map_unnormalizedExceptionalWallRectangle_eq_rectangle ha t x]
  dsimp only
  rw [hm]
  exact map_wallTailTrapezoidLaw_eq_rectangle_twoColumns hT hθ hα

end HalfSpaceKPZ.Polymer
