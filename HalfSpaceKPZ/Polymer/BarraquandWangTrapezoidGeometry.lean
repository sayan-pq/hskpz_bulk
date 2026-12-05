module

public import HalfSpaceKPZ.Polymer.BarraquandWangFiniteArrays
public import HalfSpaceKPZ.Polymer.GeometricRSKSymmetricType
public import HalfSpaceKPZ.Polymer.PolymerAnchorStrip
public import HalfSpaceKPZ.Polymer.PolymerFold

/-! # The reflected order ideal of the Barraquand–Wang trapezoid -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- The reflected trapezoid inside the square of side `2*T+1`. Its rows point up
and its columns point right. -/
@[expose] def grskReflectedTrapezoid {T : ℤ} (m : ℤ) :
    Finset (Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) :=
  Finset.univ.filter fun p => (p.1.val:ℤ)+p.2.val ≤ 2*T ∧
    ((p.1.val:ℤ) ≤ T-m ∨ (p.2.val:ℤ) ≤ T-m)

/-- Reflect a coordinate pair to its representative below the half-space wall. -/
@[expose] def grskTrapezoidLowerSite {n : ℕ} (p : Fin n × Fin n) : Site :=
  (max p.1.val p.2.val,min p.1.val p.2.val)

/-- Reflecting the half-space trapezoid produces exactly this symmetric order ideal. -/
theorem mem_grskReflectedTrapezoid_iff_lowerSite {T m : ℤ}
    (p : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) :
    p ∈ grskReflectedTrapezoid m ↔ grskTrapezoidLowerSite p ∈ wallTailTrapezoid T m := by
  simp only [grskReflectedTrapezoid, Finset.mem_filter, Finset.mem_univ, true_and,
    grskTrapezoidLowerSite, mem_wallTailTrapezoid]
  rcases le_total (p.1.val:ℤ) (p.2.val:ℤ) with h | h
  · rw [max_eq_right h,min_eq_left h]
    omega
  · rw [max_eq_left h,min_eq_right h]
    omega

theorem mem_grskReflectedTrapezoid_swap {T m : ℤ}
    (p : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) :
    p.swap ∈ grskReflectedTrapezoid m ↔ p ∈ grskReflectedTrapezoid m := by
  simp [grskReflectedTrapezoid,add_comm,or_comm]

theorem grskReflectedTrapezoid_downward {T m : ℤ}
    {p q : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)}
    (hp : p ∈ grskReflectedTrapezoid m) (hqp : q ≤ p) : q ∈ grskReflectedTrapezoid m := by
  simp only [grskReflectedTrapezoid, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  change q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val at hqp
  omega

/-- The row-major insertion order restricted to the reflected trapezoid. -/
@[expose] def grskReflectedTrapezoidOrder (T m : ℤ) : List
    (Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) :=
  (grskRowMajor _ _).filter fun p => decide (p ∈ grskReflectedTrapezoid m)

theorem mem_grskReflectedTrapezoidOrder {T m : ℤ}
    (p : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) :
    p ∈ grskReflectedTrapezoidOrder T m ↔ p ∈ grskReflectedTrapezoid m := by
  simp [grskReflectedTrapezoidOrder, mem_grskRowMajor]

theorem pairwise_grskReflectedTrapezoidOrder (T m : ℤ) :
    (grskReflectedTrapezoidOrder T m).Pairwise (fun p q => ¬ q ≤ p) :=
  (pairwise_grskRowMajor _ _).sublist (List.filter_sublist ..)

/-- The reflected trapezoid sweep preserves symmetry. -/
theorem grskReflectedTrapezoidSweep_symmetric (T m : ℤ)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) (hW : grskTranspose W = W) :
    grskTranspose (grskSweep (grskReflectedTrapezoidOrder T m) W) =
      grskSweep (grskReflectedTrapezoidOrder T m) W :=
  grskTranspose_sweep_of_swap_mem _ (pairwise_grskReflectedTrapezoidOrder T m)
    (fun p hp => (mem_grskReflectedTrapezoidOrder p.swap).mpr
      ((mem_grskReflectedTrapezoid_swap p).mpr ((mem_grskReflectedTrapezoidOrder p).mp hp))) W hW

/-- The terminal cell corresponding to the half-space endpoint `(T+k,T-k)`. -/
@[expose] def grskReflectedTrapezoidCorner {T m k : ℤ} (hm : 0 ≤ m) (hk : k ∈ Finset.Icc m T) :
    Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1) :=
  ⟨⟨(T-k).toNat, by have h := Finset.mem_Icc.mp hk; omega⟩,
    ⟨(T+k).toNat, by have h := Finset.mem_Icc.mp hk; omega⟩⟩

theorem grskReflectedTrapezoidCorner_site {T m k : ℤ} (hm : 0 ≤ m) (hk : k ∈ Finset.Icc m T) :
    let p := grskReflectedTrapezoidCorner hm hk
    ((p.2.val:ℤ),(p.1.val:ℤ)) = (robinWallTailSite T k : Site) := by
  have h := Finset.mem_Icc.mp hk
  change (((T+k).toNat:ℤ),((T-k).toNat:ℤ)) = (T+k,T-k)
  exact Prod.ext (Int.toNat_of_nonneg (by omega)) (Int.toNat_of_nonneg (by omega))

theorem grskReflectedTrapezoidCorner_mem {T m k : ℤ} (hm : 0 ≤ m) (hk : k ∈ Finset.Icc m T) :
    grskReflectedTrapezoidCorner hm hk ∈ grskReflectedTrapezoid m := by
  let p := grskReflectedTrapezoidCorner hm hk
  have hp := grskReflectedTrapezoidCorner_site hm hk
  change ((p.2.val:ℤ),(p.1.val:ℤ)) = (T+k,T-k) at hp
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  have h := Finset.mem_Icc.mp hk
  change p ∈ grskReflectedTrapezoid m
  simp only [grskReflectedTrapezoid, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem grskReflectedTrapezoidOrder_filter_corner {T m k : ℤ}
    (hm : 0 ≤ m) (hk : k ∈ Finset.Icc m T) :
    let p := grskReflectedTrapezoidCorner hm hk
    (grskReflectedTrapezoidOrder T m).filter (fun q => decide (q ≤ p)) =
      (grskRowMajor _ _).filter (fun q => decide (q ≤ p)) := by
  intro p
  unfold grskReflectedTrapezoidOrder
  rw [List.filter_filter]
  apply List.filter_congr
  intro q _
  by_cases h : q ≤ p
  · have hmem := grskReflectedTrapezoid_downward (grskReflectedTrapezoidCorner_mem hm hk) h
    simp [h,hmem]
  · simp [h]

/-- At a terminal antidiagonal cell the ideal sweep agrees with the cell's rectangular
prefix. Later insertions in the ideal are on other diagonals. -/
theorem grskReflectedTrapezoidSweep_corner_eq_prefix {T m k : ℤ}
    (hm : 0 ≤ m) (hk : k ∈ Finset.Icc m T) (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) :
    let p := grskReflectedTrapezoidCorner hm hk
    grskSweep (grskReflectedTrapezoidOrder T m) W p = grskPrefix W p p := by
  intro p
  have hp := grskReflectedTrapezoidCorner_site hm hk
  change ((p.2.val:ℤ),(p.1.val:ℤ)) = (T+k,T-k) at hp
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  rw [grskSweep_filter_prefix _ (pairwise_grskReflectedTrapezoidOrder T m) p p rfl]
  · rw [grskReflectedTrapezoidOrder_filter_corner hm hk]
    rfl
  · intro q hq hqp he
    have hq' := (mem_grskReflectedTrapezoidOrder q).mp hq
    simp only [grskReflectedTrapezoid, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    change ¬ (q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val) at hqp
    unfold grskDiagonal at he
    omega

private theorem grskPrefixCorner_eq_partition {m n : ℕ} (w : Site → ℝ)
    (W : GRSKRectangle m (n+1)) (hW : ∀ p, (W p).val = w (p.2.val,p.1.val))
    (i : Fin m) (j : Fin (n+1)) :
    (grskPrefix W (i,j) (i,j)).val = partition w (0,0) (j.val,i.val) := by
  have h := grskPrefixProduct_one_eq_stripFlagMinor W i j
  have hcorner : grskPrefixProduct W (i,j) 1 = (grskPrefix W (i,j) (i,j)).val := by
    simp [grskPrefixProduct,grskDiagonalProduct,grskDiagonalCell]
  have hrows : grskRows W (Nat.succ_le_of_lt i.isLt) = verticalStripRows w 0 0 (i.val+1) (n+1) := by
    unfold grskRows verticalStripRows
    congr 1
    funext p q
    rw [hW]
    simp
  rw [hcorner,hrows,stripFlagMinor_one _ (by omega) (Nat.succ_le_of_lt j.isLt)] at h
  have hj : (⟨j.val+1-1,by omega⟩ : Fin (n+1)) = j := Fin.ext (by simp)
  rw [hj,verticalStripTransfer_apply_eq_partition] at h
  simpa only [zero_add] using h

/-- The symmetric ideal corner equals the symmetric lattice partition at the same
terminal point. No path or corner outside the ideal enters this identity. -/
theorem grskReflectedTrapezoidSweep_corner_eq_partition {T m k : ℤ}
    (hm : 0 ≤ m) (hk : k ∈ Finset.Icc m T) (w : Site → ℝ)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1))
    (hW : ∀ p, (W p).val = w (p.2.val,p.1.val)) :
    let p := grskReflectedTrapezoidCorner hm hk
    (grskSweep (grskReflectedTrapezoidOrder T m) W p).val = partition w (0,0) (robinWallTailSite T k) := by
  intro p
  rw [grskReflectedTrapezoidSweep_corner_eq_prefix hm hk, grskPrefixCorner_eq_partition w W hW,
    grskReflectedTrapezoidCorner_site hm hk]

/-- The half-space terminal sum is twice the sum of the reflected ideal's
corner coordinates. The factor two includes the wall endpoint. -/
theorem halfWallTailSum_eq_twice_grskReflectedTrapezoid_corners {T m : ℤ}
    (hm : 0 ≤ m) (bulk : Site → ℝ) (boundary : ℤ → ℝ)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1))
    (hW : ∀ p, (W p).val = symmetricWeights bulk boundary (p.2.val,p.1.val)) :
    (∑ k ∈ Finset.Icc m T, partition (halfWeights bulk boundary) (0,0) (robinWallTailSite T k)) =
      2 * ((Finset.Icc m T).attach.sum fun k =>
        (grskSweep (grskReflectedTrapezoidOrder T m) W (grskReflectedTrapezoidCorner hm k.property)).val) := by
  rw [← (Finset.sum_attach (s := Finset.Icc m T))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [grskReflectedTrapezoidSweep_corner_eq_partition hm k.property _ W hW]
  have hk := Finset.mem_Icc.mp k.property
  apply (partition_half_eq_two_symmetric_of_diagonal bulk boundary 0 _).1
  change 0 ≤ (T+(k:ℤ))-(T-(k:ℤ))
  omega

/-- Extend the trapezoid input by the positive value one outside its finite domain. -/
@[expose] def paddedTrapezoidWeight {T m : ℤ} (w : wallTailTrapezoid T m → ℝ) (v : Site) : ℝ :=
  if hv : v ∈ wallTailTrapezoid T m then w ⟨v,hv⟩ else 1

private theorem paddedTrapezoidWeight_pos {T m : ℤ} {w : wallTailTrapezoid T m → ℝ}
    (hw : ∀ v, 0 < w v) (v : Site) : 0 < paddedTrapezoidWeight w v := by
  unfold paddedTrapezoidWeight
  split_ifs with h
  · exact hw ⟨v,h⟩
  · exact one_pos

/-- The finite trapezoid input reflected to a symmetric positive square, with the diagonal
weights divided by two. The entries outside the ideal provide positive padding. -/
@[expose] def grskReflectedTrapezoidInput {T m : ℤ} (w : wallTailTrapezoid T m → ℝ) (hw : ∀ v, 0 < w v) :
    GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1) := fun p =>
  ⟨symmetricWeights (paddedTrapezoidWeight w) (fun i => paddedTrapezoidWeight w (i,i)) (p.2.val,p.1.val), by
    unfold symmetricWeights
    split_ifs
    · exact paddedTrapezoidWeight_pos hw _
    · exact div_pos (paddedTrapezoidWeight_pos hw _) (by norm_num)
    · exact paddedTrapezoidWeight_pos hw _⟩

theorem grskReflectedTrapezoidInput_symmetric {T m : ℤ} (w : wallTailTrapezoid T m → ℝ)
    (hw : ∀ v, 0 < w v) : grskTranspose (grskReflectedTrapezoidInput w hw) = grskReflectedTrapezoidInput w hw := by
  funext p
  apply Subtype.ext
  exact symmetricWeights_swap (paddedTrapezoidWeight w) (fun i => paddedTrapezoidWeight w (i,i))
    (p.2.val,p.1.val)

/-- On the independent half of the reflected ideal the input is exactly the original trapezoid
array, with the diagonal divided by two. -/
theorem grskReflectedTrapezoidInput_apply {T m : ℤ} (w : wallTailTrapezoid T m → ℝ)
    (hw : ∀ v, 0 < w v) {p : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)}
    (hp : p ∈ grskReflectedTrapezoid m) :
    let v : wallTailTrapezoid T m := ⟨grskTrapezoidLowerSite p,
      (mem_grskReflectedTrapezoid_iff_lowerSite p).mp hp⟩
    (grskReflectedTrapezoidInput w hw p).val = if p.1 = p.2 then w v/2 else w v := by
  intro v
  have hpv := v.property
  change grskTrapezoidLowerSite p ∈ wallTailTrapezoid T m at hpv
  change symmetricWeights (paddedTrapezoidWeight w) (fun i => paddedTrapezoidWeight w (i,i))
    (p.2.val,p.1.val) = _
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · have hlt : (p.1.val:ℤ) < p.2.val := by exact_mod_cast h
    have hv : grskTrapezoidLowerSite p = ((p.2.val:ℤ),(p.1.val:ℤ)) := by
      unfold grskTrapezoidLowerSite
      rw [max_eq_right hlt.le,min_eq_left hlt.le]
    simp only [symmetricWeights, hlt, ite_true, h.ne, ite_false]
    change paddedTrapezoidWeight w (p.2.val,p.1.val) = w ⟨grskTrapezoidLowerSite p,hpv⟩
    rw [← hv, paddedTrapezoidWeight, dite_eq_left hpv]
  · have hv : grskTrapezoidLowerSite p = ((p.2.val:ℤ),(p.2.val:ℤ)) := by simp [grskTrapezoidLowerSite,h]
    simp only [h, symmetricWeights_diagonal, ite_true]
    change paddedTrapezoidWeight w (p.2.val,p.2.val)/2 = w ⟨grskTrapezoidLowerSite p,hpv⟩/2
    rw [← hv, paddedTrapezoidWeight, dite_eq_left hpv]
  · have hlt : (p.2.val:ℤ) < p.1.val := by exact_mod_cast h
    have hv : grskTrapezoidLowerSite p = ((p.1.val:ℤ),(p.2.val:ℤ)) := by
      unfold grskTrapezoidLowerSite
      rw [max_eq_left hlt.le,min_eq_right hlt.le]
    have hn : (p.2.val:ℤ) ≠ p.1.val := hlt.ne
    simp only [symmetricWeights, hlt.not_gt, ite_false, hn, h.ne.symm, Prod.swap_prod_mk]
    change paddedTrapezoidWeight w (p.1.val,p.2.val) = w ⟨grskTrapezoidLowerSite p,hpv⟩
    rw [← hv, paddedTrapezoidWeight, dite_eq_left hpv]

/-- The actual finite Barraquand–Wang trapezoid observable is twice the sum of the terminal
corner coordinates of its reflected ideal. -/
theorem wallTailTrapezoidObservable_eq_twice_grskReflectedTrapezoid_corners {T m : ℤ}
    (hm : 0 ≤ m) (w : wallTailTrapezoid T m → ℝ) (hw : ∀ v, 0 < w v) :
    wallTailTrapezoidObservable T m w = 2 * ∑ k ∈ (Finset.Icc m T).attach,
      ((grskSweep (grskReflectedTrapezoidOrder T m) (grskReflectedTrapezoidInput w hw))
        (grskReflectedTrapezoidCorner hm k.property)).val := by
  let bulk := paddedTrapezoidWeight w
  let wall (i : ℤ) := paddedTrapezoidWeight w (i,i)
  have hrestrict (v : wallTailTrapezoid T m) : w v = halfWeights bulk wall v.val := by
    have hv := (mem_wallTailTrapezoid T m v.val).mp v.property
    by_cases h : v.val.2 < v.val.1
    · simp [halfWeights,h,bulk,paddedTrapezoidWeight,v.property]
    · have he : v.val.1 = v.val.2 := by omega
      have hd : (v.val.1,v.val.1) = v.val := Prod.ext rfl he
      simpa [halfWeights,h,he,wall] using
        (show w v = paddedTrapezoidWeight w (v.val.1,v.val.1) by
          rw [hd,paddedTrapezoidWeight,dite_eq_left v.property])
  have h := congrArg (wallTailTrapezoidObservable T m) (funext hrestrict)
  rw [wallTailTrapezoidObservable_restrict] at h
  exact h.trans (halfWallTailSum_eq_twice_grskReflectedTrapezoid_corners hm bulk wall
    (grskReflectedTrapezoidInput w hw) fun _ => rfl)

end HalfSpaceKPZ.Polymer
