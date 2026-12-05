module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeFiniteStartFlow
public import HalfSpaceKPZ.Polymer.TropicalRankThreePathTransforms
public import HalfSpaceKPZ.Polymer.TropicalRankThreePoissonClocks

/-! # Exact polygonal realization of a finite rank-three word -/

noncomputable section
public section

open Finset Set
open scoped Classical NNReal

namespace HalfSpaceKPZ.Polymer

@[expose] def rankThreeUnitRamp (t : ℝ) : ℝ := min 1 (max 0 t)

private theorem unitRamp_shift_diff (k r : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    rankThreeUnitRamp ((k:ℝ)+t-r)-rankThreeUnitRamp ((k:ℝ)-r) = if r=k then t else 0 := by
  rcases lt_trichotomy r k with h | rfl | h
  · have he : (r:ℝ)+1≤k := by exact_mod_cast (Nat.succ_le_of_lt h)
    simp only [rankThreeUnitRamp,ite_eq_right h.ne]
    have h0 : 1≤(k:ℝ)-r := by linarith
    have h1 : 1≤(k:ℝ)+t-r := by linarith only [h0,ht.1]
    rw [max_eq_right (zero_le_one.trans h0),max_eq_right (zero_le_one.trans h1),
      min_eq_left h0,min_eq_left h1,sub_self]
  · simp only [rankThreeUnitRamp,ite_true,show (r:ℝ)+t-r=t by ring,sub_self,
      max_eq_right ht.1,min_eq_right ht.2,max_self,min_eq_right zero_le_one,sub_zero]
  · have he : (k:ℝ)+1≤r := by exact_mod_cast (Nat.succ_le_of_lt h)
    simp only [rankThreeUnitRamp,ite_eq_right h.ne']
    rw [max_eq_left (by linarith only [he,ht.2]),max_eq_left (by linarith only [he]),sub_self]

/-- Extend a finite word by repeating letter zero after it ends. -/
@[expose] def rankThreeWordLetter (w : RankThreeWord) (k : ℕ) : Fin 3 :=
  if hk : k<w.length then w.letters ⟨k,hk⟩ else 0

/-- Polygonal cumulative raw input counts. Each unit interval contains
one letter ramp. The extension after the observed word only uses line zero. -/
@[expose] def rankThreeWordDriver (w : RankThreeWord) (j : ℕ) : C(ℝ,ℝ) := by
  let g (t : ℝ) := (∑ i : Fin w.length, if (w.letters i:ℕ)=j then rankThreeUnitRamp (t-i.val) else 0)+
    (if j=0 then max 0 (t-w.length) else 0)
  refine ⟨g,?_⟩
  unfold g
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    unfold rankThreeUnitRamp
    split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

theorem rankThreeWordDriver_zero (w : RankThreeWord) (j : ℕ) : rankThreeWordDriver w j 0 = 0 := by
  unfold rankThreeWordDriver
  have hs (i : Fin w.length) : rankThreeUnitRamp ((0:ℝ)-i.val) = 0 := by
    rw [rankThreeUnitRamp,max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg i.val)),min_eq_right zero_le_one]
  simp only [ContinuousMap.coe_mk,hs,ite_self,sum_const_zero,zero_add]
  have ht : max (0:ℝ) (0-w.length) = 0 := max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg w.length))
  rw [ht,ite_self]

theorem monotone_rankThreeWordDriver (w : RankThreeWord) (j : ℕ) : Monotone (rankThreeWordDriver w j) := by
  intro s t h
  unfold rankThreeWordDriver
  simp only [ContinuousMap.coe_mk]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    split_ifs
    · exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))
    · rfl
  · split_ifs
    · exact max_le_max le_rfl (sub_le_sub_right h _)
    · rfl

/-- Each interval advances exactly the raw input line given by the
corresponding letter. -/
theorem rankThreeWordDriver_unitStep (w : RankThreeWord) (k j : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    rankThreeWordDriver w j (k+t)-rankThreeWordDriver w j k =
      if j=(rankThreeWordLetter w k:ℕ) then t else 0 := by
  let F (s : ℝ) := ∑ i : Fin w.length, if (w.letters i:ℕ)=j then rankThreeUnitRamp (s-i.val) else 0
  let G (s : ℝ) := if j=0 then max 0 (s-w.length) else 0
  change (F (k+t)+G (k+t))-(F k+G k) = _
  rw [show (F (k+t)+G (k+t))-(F k+G k) = (F (k+t)-F k)+(G (k+t)-G k) by ring]
  have hF : F (k+t)-F k = ∑ i : Fin w.length, if (w.letters i:ℕ)=j then (if i.val=k then t else 0) else 0 := by
    unfold F
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs with hi hi'
    · rw [unitRamp_shift_diff k i.val ht,ite_eq_left hi']
    · rw [unitRamp_shift_diff k i.val ht,ite_eq_right hi']
    · rw [sub_self]
  rw [hF]
  by_cases hk : k<w.length
  · let i : Fin w.length := ⟨k,hk⟩
    have hL : (k:ℝ)+1≤w.length := by exact_mod_cast (Nat.succ_le_of_lt hk)
    have hG : G (k+t)-G k = 0 := by
      unfold G
      rw [max_eq_left (by linarith only [hL,ht.2]),max_eq_left (by linarith only [hL]),sub_self]
    rw [hG,add_zero,rankThreeWordLetter,dite_eq_left hk,Finset.sum_eq_single i]
    · change (if (w.letters i:ℕ)=j then (if k=k then t else 0) else 0) = _
      simp only [ite_true,show (w.letters i:ℕ)=j ↔ j=(w.letters i:ℕ) from eq_comm]
      rfl
    · intro r _ hr
      have hne : r.val≠k := fun h ↦ hr (Fin.ext h)
      simp [hne]
    · intro hi
      exact (hi (mem_univ i)).elim
  · have hL : (w.length:ℝ)≤k := by exact_mod_cast not_lt.mp hk
    have hSum : (∑ i : Fin w.length, if (w.letters i:ℕ)=j then (if i.val=k then t else 0) else 0)=0 := by
      apply sum_eq_zero
      intro i _
      have hi : i.val≠k := by omega
      simp [hi]
    rw [hSum,zero_add,rankThreeWordLetter,dite_eq_right hk]
    unfold G
    rw [max_eq_right (by linarith only [hL,ht.1]),max_eq_right (by linarith only [hL])]
    change ((if j=0 then (k:ℝ)+t-w.length else 0)-(if j=0 then (k:ℝ)-w.length else 0)) =
      if j=0 then t else 0
    split_ifs <;> ring

private theorem rankThreeInsertWord_append (x : RankThreeIntegralArray) (u v : List (Fin 3)) :
    rankThreeInsertWord x (u++v) = rankThreeInsertWord (rankThreeInsertWord x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append,rankThreeInsertWord,ih]

private theorem rankThreeReadWord_eq_insertWord (x : RankThreeIntegralArray) (letter : ℕ → Fin 3) (n : ℕ) :
    x.readWord letter n = rankThreeInsertWord x (List.ofFn (fun i : Fin n ↦ letter i.val)) := by
  induction n with
  | zero => rw [RankThreeIntegralArray.readWord,List.ofFn_zero,rankThreeInsertWord]
  | succ n ih =>
    rw [RankThreeIntegralArray.readWord,List.ofFn_succ_last,rankThreeInsertWord_append]
    simpa only [Fin.val_last,Fin.val_castSucc,rankThreeInsertWord] using congrArg
      (fun y : RankThreeIntegralArray ↦ (y.insert (letter n)).1) ih

/-- At the end of the word the actual finite-start update of its
polygonal input is exactly its Markov-chain insertion. -/
theorem tropicalRankThreeUpdate_wordDriver_end (x : RankThreeIntegralArray) (hx : x.Interlaces)
    (w : RankThreeWord) :
    tropicalRankThreeUpdate x.toTropicalState (rankThreeWordDriver w) w.length =
      (rankThreeInsertWord x (List.ofFn w.letters)).toTropicalState := by
  rw [tropicalRankThreeUpdate_eq_wordGrid x hx (rankThreeWordDriver w) (rankThreeWordLetter w)
    (fun j _ ↦ rankThreeWordDriver_zero w j) (fun k j t ht ↦ rankThreeWordDriver_unitStep w k j ht),
    rankThreeReadWord_eq_insertWord]
  congr 3
  funext i
  exact dite_eq_left i.isLt

/-- Align a physical observation time to the end of a word with a
continuous time change. Flat sections are allowed for empty bins. -/
theorem tropicalRankThreeUpdate_wordDriver_clock_end (x : RankThreeIntegralArray) (hx : x.Interlaces)
    (w : RankThreeWord) (φ : C(ℝ,ℝ)) (hφ : Monotone φ) (h0 : φ 0=0)
    (t : ℝ) (ht : φ t=(w.length:ℝ)) :
    tropicalRankThreeUpdate x.toTropicalState (fun j ↦ (rankThreeWordDriver w j).comp φ) t =
      (rankThreeInsertWord x (List.ofFn w.letters)).toTropicalState := by
  rw [tropicalRankThreeUpdate_comp _ _ _ hφ h0,ht,tropicalRankThreeUpdate_wordDriver_end x hx]

/-- Any physical observation aligned with an integer prefix of the word
gives exactly the insertion of that prefix. -/
theorem tropicalRankThreeUpdate_wordDriver_clock_prefix (x : RankThreeIntegralArray) (hx : x.Interlaces)
    (w : RankThreeWord) (φ : C(ℝ,ℝ)) (hφ : Monotone φ) (h0 : φ 0=0)
    (t : ℝ) (k : ℕ) (hk : k≤w.length) (ht : φ t=(k:ℝ)) :
    tropicalRankThreeUpdate x.toTropicalState (fun j ↦ (rankThreeWordDriver w j).comp φ) t =
      (rankThreeInsertWord x (List.ofFn (fun i : Fin k ↦ w.letters ⟨i.val,i.isLt.trans_le hk⟩))).toTropicalState := by
  rw [tropicalRankThreeUpdate_comp _ _ _ hφ h0,ht,
    tropicalRankThreeUpdate_eq_wordGrid x hx (rankThreeWordDriver w) (rankThreeWordLetter w)
      (fun j _ ↦ rankThreeWordDriver_zero w j) (fun k j v hv ↦ rankThreeWordDriver_unitStep w k j hv),
    rankThreeReadWord_eq_insertWord]
  congr 3
  funext i
  exact dite_eq_left (i.isLt.trans_le hk)

/-- Cumulative counts at an integer prefix time. -/
theorem rankThreeWordDriver_at_integer (w : RankThreeWord) (j k : ℕ) (hk : k≤w.length) :
    rankThreeWordDriver w j k = ∑ i : Fin w.length, if i.val<k ∧ (w.letters i:ℕ)=j then 1 else 0 := by
  have hEnd : (k:ℝ)≤w.length := by exact_mod_cast hk
  have hUnit (i : Fin w.length) : rankThreeUnitRamp ((k:ℝ)-i.val) = if i.val<k then 1 else 0 := by
    unfold rankThreeUnitRamp
    by_cases h : i.val<k
    · have hCast : (i.val:ℝ)+1≤k := by exact_mod_cast (Nat.succ_le_of_lt h)
      have hOne : 1≤(k:ℝ)-i.val := by linarith only [hCast]
      rw [max_eq_right (zero_le_one.trans hOne),min_eq_left hOne,ite_eq_left h]
    · rw [max_eq_left (sub_nonpos.mpr (by exact_mod_cast not_lt.mp h)),min_eq_right zero_le_one,ite_eq_right h]
  unfold rankThreeWordDriver
  simp only [ContinuousMap.coe_mk,max_eq_left (sub_nonpos.mpr hEnd),ite_self,add_zero,hUnit]
  apply sum_congr rfl
  intro i _
  by_cases h₀ : i.val<k <;> by_cases h₁ : (w.letters i:ℕ)=j <;> simp [h₀,h₁]

/-- The cumulative clock that lays each bin's letters uniformly across
that bin and keeps the clock constant on empty bins. -/
@[expose] def rankThreeWordBinClock {n : ℕ} (edge : Fin (n+1) → ℝ) (count : Fin n → ℕ) : C(ℝ,ℝ) :=
  ⟨fun t ↦ ∑ j : Fin n, (count j:ℝ) *
      rankThreeUnitRamp ((t-edge j.castSucc)/(edge j.succ-edge j.castSucc)),by
    apply continuous_finsetSum
    intro j _
    unfold rankThreeUnitRamp
    fun_prop⟩

theorem monotone_rankThreeWordBinClock {n : ℕ} (edge : Fin (n+1) → ℝ) (count : Fin n → ℕ)
    (hEdge : StrictMono edge) : Monotone (rankThreeWordBinClock edge count) := by
  intro s t hst
  simp only [rankThreeWordBinClock,ContinuousMap.coe_mk]
  apply sum_le_sum
  intro j _
  have h : 0 < edge j.succ-edge j.castSucc := sub_pos.mpr (hEdge Fin.castSucc_lt_succ)
  exact mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hst _) h.le)))
    (Nat.cast_nonneg _)

/-- At the grid edges the physical clock is the length of the word
formed by all preceding bins. -/
theorem rankThreeWordBinClock_edge {n : ℕ} (edge : Fin (n+1) → ℝ) (count : Fin n → ℕ)
    (hEdge : StrictMono edge) (k : Fin (n+1)) :
    rankThreeWordBinClock edge count (edge k) = ∑ j : Fin n, if j.castSucc<k then (count j:ℝ) else 0 := by
  simp only [rankThreeWordBinClock,ContinuousMap.coe_mk]
  apply sum_congr rfl
  intro j _
  have h : 0 < edge j.succ-edge j.castSucc := sub_pos.mpr (hEdge Fin.castSucc_lt_succ)
  by_cases hj : j.castSucc<k
  · have hNext : j.succ≤k := by
      change j.val+1≤k.val
      exact Nat.succ_le_of_lt (show j.val<k.val from hj)
    have hNum : edge j.succ-edge j.castSucc ≤ edge k-edge j.castSucc :=
      sub_le_sub_right (hEdge.monotone hNext) _
    have hOne := (one_le_div h).mpr hNum
    rw [rankThreeUnitRamp,max_eq_right (zero_le_one.trans hOne),min_eq_left hOne,mul_one,ite_eq_left hj]
  · have hNum : edge k-edge j.castSucc≤0 := sub_nonpos.mpr (hEdge.monotone (le_of_not_gt hj))
    have hZero := div_nonpos_of_nonpos_of_nonneg hNum h.le
    rw [rankThreeUnitRamp,max_eq_left hZero,min_eq_right zero_le_one,mul_zero,ite_eq_right hj]

/-- Two monotone interpolations of the same bin endpoints can differ
inside that bin by at most its total count. -/
theorem abs_sub_le_binIncrement {f g : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hf : MonotoneOn f (Icc a b)) (hg : MonotoneOn g (Icc a b))
    (hA : f a=g a) (hB : f b=g b) : |f t-g t|≤f b-f a := by
  have ha : a ∈ Icc a b := ⟨le_rfl,ht.1.trans ht.2⟩
  have hb : b ∈ Icc a b := ⟨ha.2,le_rfl⟩
  rw [abs_sub_le_iff]
  exact ⟨sub_le_sub (hf ht hb ht.2) (hA ▸ hg ha ht ht.1),
    sub_le_sub (hB ▸ hg ht hb ht.2) (hf ha ht ht.1)⟩

end HalfSpaceKPZ.Polymer
