module

public import HalfSpaceKPZ.Polymer.LineEnsembleDisjointPassage
public import HalfSpaceKPZ.Polymer.AiryRankedTimeReflection

/-! # Disjoint passage with the endpoint lists in the reverse-melon identity -/

noncomputable section
public section

open Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The first `k` paths start at zero, and the last one starts at `x`. -/
@[expose] def melonStaggeredStarts (k : ℕ) (x : ℝ) (i : Fin (k+1)) : ℝ :=
  if i.val < k then 0 else x

/-- The first path ends at `v`, and the other `k` paths end at `u`. -/
@[expose] def melonStaggeredEnds (k : ℕ) (v u : ℝ) (i : Fin (k+1)) : ℝ :=
  if i = 0 then v else u

private def stepClocks {d : ℕ} (j : Fin (d+1)) (s t : ℝ) (r : Fin (d+2)) : ℝ :=
  if r.val ≤ j.val then s else t

private theorem stepClocks_mem {d : ℕ} (j : Fin (d+1)) {s t : ℝ} (hst : s ≤ t) :
    stepClocks j s t ∈ lineEnsembleJumpTimes d s t := by
  refine ⟨fun r r' hrr ↦ ?_,?_,?_⟩
  · by_cases h : r'.val ≤ j.val
    · simp only [stepClocks,ite_eq_left h,ite_eq_left ((show r.val ≤ r'.val from hrr).trans h),le_rfl]
    · simp only [stepClocks,ite_eq_right h]
      split <;> first | exact hst | exact le_rfl
  · simp only [stepClocks,Fin.val_zero,Nat.zero_le,ite_true]
  · simp only [stepClocks,Fin.val_last,ite_eq_right j.isLt.not_ge]

private theorem pathWeight_stepClocks {d : ℕ} (f : ℕ → C(ℝ,ℝ)) (j : Fin (d+1)) (s t : ℝ) :
    lineEnsemblePathWeight f 0 d (stepClocks j s t) = f (d-j.val) t-f (d-j.val) s := by
  unfold lineEnsemblePathWeight
  rw [Finset.sum_eq_single j]
  · simp only [stepClocks,Fin.val_castSucc,Fin.val_succ,le_rfl,Nat.not_succ_le_self,ite_true,ite_false,Nat.zero_add]
  · intro r _ hr
    have hr' : r.val ≠ j.val := fun h ↦ hr (Fin.ext h)
    rcases lt_or_gt_of_ne hr' with h | h
    · simp only [stepClocks,Fin.val_succ,Fin.val_castSucc,ite_eq_left h.le,
        ite_eq_left (Nat.succ_le_of_lt h),sub_self]
    · simp only [stepClocks,Fin.val_succ,Fin.val_castSucc,ite_eq_right (by omega : ¬ r.val+1 ≤ j.val),
        ite_eq_right h.not_ge,sub_self]
  · simp

private def extendClock {w d : ℕ} (p : Fin (w+2) → ℝ) (r : Fin (d+2)) : ℝ :=
  p ⟨min r.val (w+1),by omega⟩

private theorem extendClock_mem {w d : ℕ} (hwd : w ≤ d) {s t : ℝ} {p : Fin (w+2) → ℝ}
    (hp : p ∈ lineEnsembleJumpTimes w s t) : extendClock p ∈ lineEnsembleJumpTimes d s t := by
  refine ⟨fun r r' hrr ↦ hp.1 (show min r.val (w+1) ≤ min r'.val (w+1) from min_le_min_right _ hrr),?_,?_⟩
  · simpa only [extendClock,Fin.val_zero,zero_min,Fin.zero_eta] using hp.2.1
  · simpa only [extendClock,Fin.val_last,min_eq_right (by omega : w+1 ≤ d+1),Fin.last] using hp.2.2

private theorem pathWeight_extendClock {d k : ℕ} (f : ℕ → C(ℝ,ℝ)) (hk : k ≤ d)
    (p : Fin (d-k+2) → ℝ) :
    lineEnsemblePathWeight f 0 d (extendClock p) = lineEnsemblePathWeight f k (d-k) p := by
  let e : Fin (d-k+1) ↪ Fin (d+1) := Fin.castLEEmb (by omega)
  let W (r : Fin (d+1)) := f (d-r.val) (extendClock p r.succ)-f (d-r.val) (extendClock p r.castSucc)
  have hS : ∑ r ∈ Finset.univ.map e, W r = ∑ r : Fin (d+1), W r := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    have hh : d-k+1 ≤ r.val := by
      by_contra! hlt
      exact hr (Finset.mem_map.mpr ⟨⟨r.val,hlt⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    simp only [W,extendClock,Fin.val_succ,Fin.val_castSucc,min_eq_right hh,
      min_eq_right (hh.trans (Nat.le_succ _)),sub_self]
  unfold lineEnsemblePathWeight
  simp only [Nat.zero_add]
  change (∑ r, W r) = _
  rw [← hS,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro r _
  have hr := r.isLt
  change f (d-r.val) (p ⟨min (r.val+1) (d-k+1),by omega⟩) -
    f (d-r.val) (p ⟨min r.val (d-k+1),by omega⟩) = _
  have h₁ : (⟨min (r.val+1) (d-k+1),by omega⟩ : Fin (d-k+2)) = r.succ :=
    Fin.ext (min_eq_left (by omega))
  have h₂ : (⟨min r.val (d-k+1),by omega⟩ : Fin (d-k+2)) = r.castSucc :=
    Fin.ext (min_eq_left hr.le)
  rw [h₁,h₂,show d-r.val = k+(d-k-r.val) by omega]

private theorem bundle_terminal_le {d k : ℕ} (hk : k ≤ d) {s : Fin (k+1) → ℝ} {u : ℝ}
    {p : Fin (k+1) → Fin (d+2) → ℝ} (hp : p ∈ disjointLineEnsembleJumpTimes d s (fun _ ↦ u))
    (i : Fin (k+1)) (r : Fin (d+2)) (hr : d+1-i.val ≤ r.val) : p i r = u := by
  have hi := i.isLt
  have h := disjointLineEnsembleJumpTimes_terminal_le_of_le hp 0 i (Fin.zero_le _) (by omega)
  simp only [Fin.val_zero,Nat.sub_zero] at h
  exact ((hp.1 i).1 (Fin.le_last _) |>.trans_eq (hp.1 i).2.2).antisymm
    (h.trans ((hp.1 i).1 hr))

private theorem exists_staggeredStarts_bundle {d k : ℕ} (hk : k ≤ d) {x u : ℝ}
    (hx : 0 ≤ x) (hxu : x ≤ u) {p : Fin (d-k+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes (d-k) x u) :
    ∃ Q ∈ disjointLineEnsembleJumpTimes d (melonStaggeredStarts k x) (fun _ ↦ u),
      ∀ i, Q i = if h : i.val < k then stepClocks ⟨d-i.val,by omega⟩ 0 u else extendClock p := by
  let Q (i : Fin (k+1)) : Fin (d+2) → ℝ :=
    if h : i.val < k then stepClocks ⟨d-i.val,by omega⟩ 0 u else extendClock p
  refine ⟨Q,⟨fun i ↦ ?_,fun i j hij r ↦ ?_⟩,fun _ ↦ rfl⟩
  · by_cases h : i.val < k
    · simpa only [Q,melonStaggeredStarts,dite_eq_left h,ite_eq_left h] using
        stepClocks_mem (⟨d-i.val,by omega⟩ : Fin (d+1)) (hx.trans hxu)
    · simpa only [Q,melonStaggeredStarts,dite_eq_right h,ite_eq_right h] using extendClock_mem (by omega : d-k ≤ d) hp
  · have hi : i.val < k := by have hj := j.isLt; omega
    have hQ : ∀ i r, 0 ≤ Q i r := by
      intro i r
      unfold Q
      split
      · unfold stepClocks
        split <;> first | exact le_rfl | exact hx.trans hxu
      · exact hx.trans (hp.2.1 ▸ hp.1 (Fin.zero_le _))
    change Q i r.succ ≤ Q j r.castSucc
    have hLeft : Q i = stepClocks ⟨d-i.val,by omega⟩ 0 u := dite_eq_left hi
    rw [hLeft,stepClocks]
    split
    · exact hQ _ _
    · rename_i h
      simp only [Fin.val_succ] at h
      unfold Q
      split
      · simp only [stepClocks,Fin.val_castSucc,ite_eq_right (by omega : ¬ r.val ≤ d-j.val),le_rfl]
      · rename_i hj
        have hEq : min r.val (d-k+1) = d-k+1 := min_eq_right (by have hj' := j.isLt; omega)
        have he : extendClock p r.castSucc = p (Fin.last (d-k+1)) := by
          simp only [extendClock,Fin.val_castSucc,hEq,Fin.last]
        rw [he,hp.2.2]

/-- The endpoint list in the forward half of the reverse-melon identity is feasible. -/
theorem disjointLineEnsembleJumpTimes_staggeredStarts_nonempty {d k : ℕ} (hk : k ≤ d)
    {x u : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) :
    (disjointLineEnsembleJumpTimes d (melonStaggeredStarts k x) (fun _ ↦ u)).Nonempty := by
  obtain ⟨p,hp,-⟩ := exists_lineEnsembleLastPassage_maximizer (fun _ ↦ 0) k (d-k) hxu
  obtain ⟨Q,hQ,-⟩ := exists_staggeredStarts_bundle hk hx hxu hp
  exact ⟨Q,hQ⟩

/-- On ordered lines, the first `k` paths in the forward endpoint list
can be fixed on the first `k` lines. The last path is then the single
last-passage problem to line `k`. This is DOV equation (28) before
subtracting the value of the first `k` paths. -/
theorem disjointLineEnsembleLastPassage_staggeredStarts {d k : ℕ} (f : ℕ → C(ℝ,ℝ)) (hk : k ≤ d)
    {x u : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hf0 : ∀ j ≤ d, f j 0 = 0)
    (hOrd : ∀ v : ℝ, 0 ≤ v → ∀ ⦃i j⦄, i ≤ j → j ≤ d → f j v ≤ f i v) :
    disjointLineEnsembleLastPassage f 0 d (melonStaggeredStarts k x) (fun _ ↦ u) =
      (∑ i : Fin k, f i.val u) + lineEnsembleLastPassage f k (d-k) x u := by
  obtain ⟨p,hp,hpMax,-⟩ := exists_lineEnsembleLastPassage_maximizer f k (d-k) hxu
  obtain ⟨Q,hQ,hQForm⟩ := exists_staggeredStarts_bundle hk hx hxu hp
  have hSum (Q' : Fin (k+1) → Fin (d+2) → ℝ) (P : Fin (d-k+2) → ℝ)
      (h : ∀ i, Q' i = if h : i.val < k then stepClocks ⟨d-i.val,by omega⟩ 0 u else extendClock P) :
      disjointLineEnsemblePathWeight f 0 d Q' = (∑ i : Fin k, f i.val u)+lineEnsemblePathWeight f k (d-k) P := by
    unfold disjointLineEnsemblePathWeight
    rw [Fin.sum_univ_castSucc,h (Fin.last k),dite_eq_right (by simp),pathWeight_extendClock f hk]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [h i.castSucc,dite_eq_left (show i.castSucc.val < k from i.isLt),pathWeight_stepClocks,
      show d-(d-i.castSucc.val) = i.val by have hi := i.isLt; simp only [Fin.val_castSucc]; omega,
      hf0 _ (by have hi := i.isLt; omega),sub_zero]
  have hLower := disjointLineEnsemblePathWeight_le_lastPassage f 0 d hQ
  rw [hSum _ _ hQForm,← hpMax] at hLower
  refine le_antisymm ?_ hLower
  obtain ⟨q,hq,hMax⟩ := exists_disjointLineEnsembleLastPassage_maximizer f 0 d ⟨Q,hQ⟩
  have hStart (i : Fin (k+1)) : 0 ≤ melonStaggeredStarts k x i := by
    unfold melonStaggeredStarts
    split <;> first | exact le_rfl | exact hx
  obtain ⟨Q',hQ',hWeight,hFlat⟩ := exists_disjointLineEnsembleJumpTimes_flatten_initial f k (by omega)
    hq hStart (fun i hi ↦ by simp only [melonStaggeredStarts,ite_eq_left hi]) hf0 hOrd
  let P (r : Fin (d-k+2)) := Q' (Fin.last k) (Fin.castLE (by omega) r)
  have hP : P ∈ lineEnsembleJumpTimes (d-k) x u := by
    refine ⟨fun _ _ h ↦ (hQ'.1 (Fin.last k)).1 h,?_,?_⟩
    · simpa only [P,Fin.castLE_zero,melonStaggeredStarts,Fin.val_last,lt_self_iff_false,ite_false] using
        (hQ'.1 (Fin.last k)).2.1
    · exact bundle_terminal_le hk hQ' (Fin.last k) _ (by simp only [Fin.val_castLE,Fin.val_last]; omega)
  have hQ'Form (i : Fin (k+1)) : Q' i = if h : i.val < k then stepClocks ⟨d-i.val,by omega⟩ 0 u else
      extendClock P := by
    funext r
    by_cases hi : i.val < k
    · rw [dite_eq_left hi,hFlat i r,stepClocks]
      have he : (r.val < d+1-i.val) ↔ r.val ≤ d-i.val := by have hi' := i.isLt; omega
      by_cases hr : r.val < d+1-i.val
      · simp only [hi,hr,and_self,ite_true,he.mp hr]
      · rw [ite_eq_right (fun h ↦ hr h.2),ite_eq_right (fun h ↦ hr (he.mpr h))]
        have hSame := hFlat i r
        rw [ite_eq_right (fun h ↦ hr h.2)] at hSame
        exact hSame.symm.trans (bundle_terminal_le hk hQ' i r (le_of_not_gt hr))
    · rw [dite_eq_right hi,show i = Fin.last k from Fin.ext (by simp only [Fin.val_last]; have h := i.isLt; omega)]
      by_cases hr : r.val ≤ d-k+1
      · simp only [extendClock,P,min_eq_left hr]
        rfl
      · rw [show extendClock P r = P (Fin.last (d-k+1)) by simp only [extendClock,min_eq_right (le_of_not_ge hr),Fin.last],hP.2.2]
        exact bundle_terminal_le hk hQ' (Fin.last k) r (by simp only [Fin.val_last]; omega)
  rw [hMax]
  refine hWeight.trans ?_
  rw [hSum _ _ hQ'Form]
  exact add_le_add_right (lineEnsemblePathWeight_le_lastPassage f k (d-k) hP) _

private def ascendingPathWeight (f : ℕ → C(ℝ,ℝ)) (k : ℕ) (p : Fin (k+2) → ℝ) : ℝ :=
  ∑ j : Fin (k+1), (f j.val (p j.succ)-f j.val (p j.castSucc))

private theorem ascendingPathWeight_eq_neg_reflect (f : ℕ → C(ℝ,ℝ)) (k : ℕ) (p : Fin (k+2) → ℝ) :
    ascendingPathWeight f k p =
      -lineEnsemblePathWeight (lineEnsembleReflectTime f) 0 k (fun j ↦ -p j.rev) := by
  unfold ascendingPathWeight lineEnsemblePathWeight
  rw [← Equiv.sum_comp Fin.revPerm
    (fun j : Fin (k+1) ↦ f j.val (p j.succ)-f j.val (p j.castSucc)),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.revPerm_apply,Fin.val_rev,Nat.add_sub_add_right,Fin.rev_succ,Fin.rev_castSucc,Nat.zero_add,
    lineEnsembleReflectTime,ContinuousMap.comp_apply,ContinuousMap.coe_mk,neg_neg]
  ring

private theorem exists_ascendingPathWeight_min (f : ℕ → C(ℝ,ℝ)) (k : ℕ) {v u : ℝ} (hvu : v ≤ u) :
    ∃ p ∈ lineEnsembleJumpTimes k v u,
      ascendingPathWeight f k p = -lineEnsembleLastPassage (lineEnsembleReflectTime f) 0 k (-u) (-v) := by
  obtain ⟨q,hq,hMax,-⟩ := exists_lineEnsembleLastPassage_maximizer (lineEnsembleReflectTime f) 0 k
    (neg_le_neg hvu)
  let p (j : Fin (k+2)) := -q j.rev
  refine ⟨p,⟨fun _ _ h ↦ neg_le_neg (hq.1 (Fin.rev_le_rev.mpr h)),?_,?_⟩,?_⟩
  · simp only [p,Fin.rev_zero,hq.2.2,neg_neg]
  · simp only [p,Fin.rev_last,hq.2.1,neg_neg]
  · rw [ascendingPathWeight_eq_neg_reflect,hMax]
    have he : (fun j ↦ -p j.rev) = q := by
      funext j
      simp only [p,Fin.rev_rev,neg_neg]
    rw [he]

private theorem neg_lastPassage_reflect_le_ascendingPathWeight (f : ℕ → C(ℝ,ℝ)) (k : ℕ) {v u : ℝ}
    {p : Fin (k+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes k v u) :
    -lineEnsembleLastPassage (lineEnsembleReflectTime f) 0 k (-u) (-v) ≤ ascendingPathWeight f k p := by
  rw [ascendingPathWeight_eq_neg_reflect]
  apply neg_le_neg
  apply lineEnsemblePathWeight_le_lastPassage
  exact ⟨fun _ _ h ↦ neg_le_neg (hp.1 (Fin.rev_le_rev.mpr h)),by simp only [Fin.rev_zero,hp.2.2],
    by simp only [Fin.rev_last,hp.2.1]⟩

private def holeClocks {d k : ℕ} (c : Fin (k+1) → ℝ) (u : ℝ) (i : Fin (k+1)) (r : Fin (d+2)) : ℝ :=
  if r.val < d+1-i.val then 0 else if r.val = d+1-i.val then c i else u

private theorem holeClocks_mem {d k : ℕ} (hk : k ≤ d) {v u : ℝ} (hv : 0 ≤ v) {c : Fin (k+1) → ℝ}
    (hc : Monotone c) (hc₀ : c 0 = v) (hcU : c (Fin.last k) ≤ u) :
    (holeClocks c u : Fin (k+1) → Fin (d+2) → ℝ) ∈
      disjointLineEnsembleJumpTimes d (fun _ ↦ 0) (melonStaggeredEnds k v u) := by
  have hLow (i : Fin (k+1)) : 0 ≤ c i := hv.trans (hc₀ ▸ hc (Fin.zero_le _))
  have hHigh (i : Fin (k+1)) : c i ≤ u := (hc (Fin.le_last _)).trans hcU
  have hNonneg (i : Fin (k+1)) (r : Fin (d+2)) : 0 ≤ holeClocks c u i r := by
    unfold holeClocks
    split
    · exact le_rfl
    · split
      · exact hLow _
      · exact (hLow _).trans (hHigh i)
  refine ⟨fun i ↦ ?_,fun i j hNext r ↦ ?_⟩
  · have hi := i.isLt
    refine ⟨fun r r' hrr ↦ ?_,?_,?_⟩
    · have hh : r.val ≤ r'.val := hrr
      unfold holeClocks
      split
      · exact hNonneg _ _
      · rename_i hn
        rw [ite_eq_right (by omega : ¬ r'.val < d+1-i.val)]
        split
        · split <;> first | exact le_rfl | exact hHigh _
        · rw [ite_eq_right (by omega : r'.val ≠ d+1-i.val)]
    · have h : 0 < d+1-i.val := by omega
      change (if (0 : ℕ) < d+1-i.val then 0 else if (0 : ℕ) = d+1-i.val then c i else u) = 0
      rw [ite_eq_left h]
    · simp only [holeClocks,Fin.val_last,ite_eq_right (by omega : ¬ d+1 < d+1-i.val),melonStaggeredEnds]
      by_cases h : i = 0
      · subst i
        simp only [Fin.val_zero,Nat.sub_zero,ite_true,hc₀]
      · have hPos : 0 < i.val := Nat.pos_of_ne_zero (fun h₀ ↦ h (Fin.ext h₀))
        simp only [h,ite_false,ite_eq_right (by omega : d+1 ≠ d+1-i.val)]
  · have hi := i.isLt
    have hj := j.isLt
    have he : d+1-i.val = (d+1-j.val)+1 := by omega
    unfold holeClocks
    simp only [Fin.val_succ,Fin.val_castSucc,he,Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
    by_cases hlt : r.val < d+1-j.val
    · simp only [hlt,ite_true,le_rfl]
    · by_cases hEq : r.val = d+1-j.val
      · simp only [hEq,lt_self_iff_false,ite_false,ite_true]
        exact hc (show i.val ≤ j.val by omega)
      · simp only [hlt,hEq,ite_false,le_rfl]

private theorem pathWeight_holeClocks_zero {d k : ℕ} (f : ℕ → C(ℝ,ℝ)) (c : Fin (k+1) → ℝ) (u : ℝ) :
    lineEnsemblePathWeight f 0 d (holeClocks c u 0) = f 0 (c 0)-f 0 0 := by
  have h : holeClocks (d := d) c u 0 = stepClocks (Fin.last d) 0 (c 0) := by
    funext r
    have hr := r.isLt
    simp only [holeClocks,stepClocks,Fin.val_zero,Fin.val_last,Nat.sub_zero]
    by_cases h : r.val ≤ d
    · have hp : r.val < d+1 := by omega
      change (if r.val < d+1 then 0 else if r.val = d+1 then c 0 else u) = _
      rw [ite_eq_left h,ite_eq_left hp]
    · have he : r.val = d+1 := by omega
      simp only [he,lt_self_iff_false,Nat.not_succ_le_self,ite_false,ite_true]
  rw [h,pathWeight_stepClocks,Fin.val_last,Nat.sub_self]

private theorem pathWeight_holeClocks_succ {d k : ℕ} (hk : k ≤ d) (f : ℕ → C(ℝ,ℝ))
    (c : Fin (k+1) → ℝ) (u : ℝ) (i : Fin k) :
    lineEnsemblePathWeight f 0 d (holeClocks c u i.succ) =
      f i.succ.val (c i.succ)-f i.succ.val 0 + (f i.val u-f i.val (c i.succ)) := by
  have hi := i.isLt
  let j : Fin d := ⟨d-i.succ.val,by simp only [Fin.val_succ]; omega⟩
  have hMid : d+1-(i.val+1) = j.val+1 := by dsimp only [j,Fin.val_succ]; omega
  let W (r : Fin (d+1)) := f (d-r.val) (holeClocks c u i.succ r.succ) -
    f (d-r.val) (holeClocks c u i.succ r.castSucc)
  let S : Finset (Fin (d+1)) := {j.castSucc,j.succ}
  have hS : ∑ r ∈ S, W r = ∑ r : Fin (d+1), W r := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    have hr₀ : r.val ≠ j.val := fun h ↦ hr (by simp [S,show r = j.castSucc from Fin.ext h])
    have hr₁ : r.val ≠ j.val+1 := fun h ↦ hr (by simp [S,show r = j.succ from Fin.ext h])
    rcases lt_or_gt_of_ne hr₀ with h | h
    · simp only [W,holeClocks,hMid,Fin.val_succ,Fin.val_castSucc,ite_eq_left (by omega : r.val+1 < j.val+1),
        ite_eq_left (by omega : r.val < j.val+1),sub_self]
    · simp only [W,holeClocks,hMid,Fin.val_succ,Fin.val_castSucc,ite_eq_right (by omega : ¬ r.val+1 < j.val+1),
        ite_eq_right (by omega : ¬ r.val < j.val+1),ite_eq_right (by omega : r.val+1 ≠ j.val+1),
        ite_eq_right hr₁,sub_self]
  have hJ : j.castSucc ∉ ({j.succ} : Finset (Fin (d+1))) := by
    simp only [Finset.mem_singleton]
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at he
    omega
  unfold lineEnsemblePathWeight
  simp only [Nat.zero_add]
  change (∑ r, W r) = _
  rw [← hS]
  simp only [S,Finset.sum_insert hJ,Finset.sum_singleton,W,holeClocks,hMid,Fin.val_succ,Fin.val_castSucc,
    lt_self_iff_false,ite_false,ite_true,Nat.lt_succ_self j.val,ite_eq_right (by omega : ¬ j.val+1+1 < j.val+1),
    ite_eq_right (by omega : j.val+1+1 ≠ j.val+1)]
  rw [show d-j.val = i.succ.val by dsimp [j]; omega,show d-(j.val+1) = i.val by dsimp [j]; omega]
  rfl

private theorem holeClocks_bundle_weight {d k : ℕ} (hk : k ≤ d) (f : ℕ → C(ℝ,ℝ))
    (hf0 : ∀ j ≤ d, f j 0 = 0) (c : Fin (k+1) → ℝ) (u : ℝ) :
    disjointLineEnsemblePathWeight f 0 d (holeClocks c u) =
      (∑ i : Fin (k+1), f i.val u) - ascendingPathWeight f k (Fin.snoc c u) := by
  unfold disjointLineEnsemblePathWeight ascendingPathWeight
  rw [Fin.sum_univ_succ (fun i ↦ lineEnsemblePathWeight f 0 d (holeClocks c u i)),pathWeight_holeClocks_zero]
  have hZero (i : Fin k) : f i.succ.val 0 = 0 := hf0 _ (by have h := i.isLt; simp only [Fin.val_succ]; omega)
  rw [hf0 0 (Nat.zero_le _),sub_zero]
  simp_rw [pathWeight_holeClocks_succ hk, hZero,sub_zero]
  let p : Fin (k+2) → ℝ := Fin.snoc c u
  change _ = _ - ∑ j : Fin (k+1), (f j.val (p j.succ)-f j.val (p j.castSucc))
  have hAsc := Fin.sum_univ_castSucc (fun j : Fin (k+1) ↦
      f j.val (p j.succ)-f j.val (p j.castSucc))
  rw [hAsc]
  simp only [p,← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
  have hC : (∑ i : Fin (k+1), f i.val (c i)) = f 0 (c 0) + ∑ i : Fin k, f i.succ.val (c i.succ) :=
    Fin.sum_univ_succ _
  have hC' : (∑ i : Fin (k+1), f i.val (c i)) = (∑ i : Fin k, f i.val (c i.castSucc)) + f k (c (Fin.last k)) :=
    Fin.sum_univ_castSucc _
  rw [Fin.sum_univ_castSucc (fun i : Fin (k+1) ↦ f i.val u)]
  simp only [Fin.val_castSucc,Fin.val_last,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith only [hC.symm.trans hC']

/-- On ordered lines the complement of the staggered terminal bundle is a
single path moving down through the first `k+1` lines. -/
theorem disjointLineEnsembleLastPassage_staggeredEnds {d k : ℕ} (f : ℕ → C(ℝ,ℝ)) (hk : k ≤ d)
    {v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hf0 : ∀ j ≤ d, f j 0 = 0)
    (hOrd : ∀ z : ℝ, 0 ≤ z → ∀ ⦃i j⦄, i ≤ j → j ≤ d → f j z ≤ f i z) :
    disjointLineEnsembleLastPassage f 0 d (fun _ ↦ 0) (melonStaggeredEnds k v u) =
      (∑ i : Fin (k+1), f i.val u) + lineEnsembleLastPassage (lineEnsembleReflectTime f) 0 k (-u) (-v) := by
  obtain ⟨p,hp,hMin⟩ := exists_ascendingPathWeight_min f k hvu
  let c (i : Fin (k+1)) := p i.castSucc
  have hc : Monotone c := fun _ _ hij ↦ hp.1 hij
  have hc₀ : c 0 = v := hp.2.1
  have hcU : c (Fin.last k) ≤ u := (hp.1 (Fin.le_last _)).trans_eq hp.2.2
  have hP : Fin.snoc c u = p := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Fin.snoc_last,hp.2.2]
    · rw [Fin.snoc_castSucc]
  have hHole := holeClocks_mem hk hv hc hc₀ hcU
  have hLower := disjointLineEnsemblePathWeight_le_lastPassage f 0 d hHole
  rw [holeClocks_bundle_weight hk f hf0,hP,hMin,sub_neg_eq_add] at hLower
  refine le_antisymm ?_ hLower
  obtain ⟨q,hq,hMax⟩ := exists_disjointLineEnsembleLastPassage_maximizer f 0 d ⟨_,hHole⟩
  obtain ⟨Q,hQ,hWeight,hFlat⟩ := exists_disjointLineEnsembleJumpTimes_flatten_initial f (k+1) (by omega)
    hq (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) hf0 hOrd
  let pivot (i : Fin (k+1)) : Fin (d+2) := ⟨d+1-i.val,by omega⟩
  let C (i : Fin (k+1)) := Q i (pivot i)
  have hC : Monotone C := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    have hi := i.isLt
    let r : Fin (d+1) := ⟨d+1-i.succ.val,by simp only [Fin.val_succ]; omega⟩
    have he : r.succ = pivot i.castSucc := by
      apply Fin.ext
      simp only [pivot,r,Fin.val_succ,Fin.val_castSucc]
      omega
    have he' : r.castSucc = pivot i.succ := Fin.ext rfl
    change Q i.castSucc (pivot i.castSucc) ≤ Q i.succ (pivot i.succ)
    rw [← he,← he']
    exact hQ.2 i.castSucc i.succ rfl r
  have hC₀ : C 0 = v := by
    have he : pivot 0 = Fin.last (d+1) := Fin.ext rfl
    change Q 0 (pivot 0) = v
    rw [he,(hQ.1 0).2.2,melonStaggeredEnds,ite_eq_left rfl]
  have hEnd (i : Fin (k+1)) : melonStaggeredEnds k v u i ≤ u := by
    unfold melonStaggeredEnds
    split <;> first | exact hvu | exact le_rfl
  have hCU : C (Fin.last k) ≤ u :=
    ((hQ.1 _).1 (Fin.le_last _)).trans ((hQ.1 _).2.2 ▸ hEnd _)
  have hQForm : Q = holeClocks C u := by
    funext i r
    have hi := i.isLt
    have hr := r.isLt
    unfold holeClocks
    by_cases hlt : r.val < d+1-i.val
    · rw [ite_eq_left hlt,hFlat,ite_eq_left ⟨hi,hlt⟩]
    · rw [ite_eq_right hlt]
      by_cases he : r.val = d+1-i.val
      · rw [ite_eq_left he]
        exact congrArg (Q i) (Fin.ext he)
      · rw [ite_eq_right he]
        have hi₁ : 1 ≤ i.val := by omega
        let j : Fin (k+1) := ⟨1,by omega⟩
        have hj : j ≠ 0 := by
          intro hh
          have := congrArg Fin.val hh
          simp [j] at this
        have hTerm := disjointLineEnsembleJumpTimes_terminal_le_of_le hQ j i
          (show j.val ≤ i.val from hi₁) (by dsimp [j]; omega)
        have hTerminal : melonStaggeredEnds k v u j = u := ite_eq_right hj
        rw [hTerminal] at hTerm
        exact (((hQ.1 _).1 (Fin.le_last _)).trans ((hQ.1 _).2.2 ▸ hEnd _)).antisymm
          (hTerm.trans ((hQ.1 _).1 (by change d+1-(i.val-1) ≤ r.val; omega)))
  have hSC : Fin.snoc C u ∈ lineEnsembleJumpTimes k v u := by
    refine ⟨?_,?_,Fin.snoc_last _ _⟩
    · rw [Fin.monotone_iff_le_succ]
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc]
        exact hCU
      · rw [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.snoc_castSucc]
        exact hC (Fin.castSucc_le_succ _)
    · have he : (0 : Fin (k+2)) = (0 : Fin (k+1)).castSucc := rfl
      rw [he,Fin.snoc_castSucc,hC₀]
  rw [hMax]
  refine hWeight.trans ?_
  rw [hQForm,holeClocks_bundle_weight hk f hf0]
  linarith only [neg_lastPassage_reflect_le_ascendingPathWeight f k hSC]

end HalfSpaceKPZ.Polymer
