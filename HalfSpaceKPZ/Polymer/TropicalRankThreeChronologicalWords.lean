module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeWordRealization
public import HalfSpaceKPZ.Polymer.TropicalRankThreePoissonDriverLimit

/-! # Chronological realization of microscopic rank-three words -/

noncomputable section
public section

open Finset Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

/-- Concatenation respects the word's order within each bin. -/
@[expose] def rankThreeChronologicalLetters (ω : ℕ → RankThreeWord) : ℕ → List (Fin 3)
  | 0 => []
  | k+1 => rankThreeChronologicalLetters ω k ++ List.ofFn (ω k).letters

@[expose] def rankThreeChronologicalWord (ω : ℕ → RankThreeWord) (k : ℕ) : RankThreeWord :=
  ⟨(rankThreeChronologicalLetters ω k).length,(rankThreeChronologicalLetters ω k).get⟩

theorem length_rankThreeChronologicalLetters (ω : ℕ → RankThreeWord) (k : ℕ) :
    (rankThreeChronologicalLetters ω k).length = ∑ j ∈ range k, (ω j).length := by
  induction k with
  | zero => simp [rankThreeChronologicalLetters]
  | succ k ih => simp [rankThreeChronologicalLetters, ih, sum_range_succ]

private theorem count_ofFn {n : ℕ} (f : Fin n → Fin 3) (i : Fin 3) :
    (List.ofFn f).count i = ∑ j, if f j = i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last,List.count_append,Fin.sum_univ_castSucc,ih]
    by_cases h : f (Fin.last n) = i
    · simp [h]
    · simp [h]

private theorem count_word_letters (w : RankThreeWord) (i : Fin 3) :
    (List.ofFn w.letters).count i = rankThreeWordCounts w i := by
  rw [rankThreeWordCounts,Finset.card_filter]
  exact count_ofFn _ _

theorem count_rankThreeChronologicalLetters (ω : ℕ → RankThreeWord) (i : Fin 3) (k : ℕ) :
    (rankThreeChronologicalLetters ω k).count i = cumulativePoissonCells rankThreePoissonClockCell i k ω := by
  induction k with
  | zero => simp [rankThreeChronologicalLetters,cumulativePoissonCells]
  | succ k ih =>
    simp only [rankThreeChronologicalLetters,List.count_append,ih,count_word_letters]
    rw [cumulativePoissonCells,cumulativePoissonCells,sum_range_succ]
    rfl

private theorem rankThreeChronologicalLetters_prefix (ω : ℕ → RankThreeWord) {k m : ℕ} (hk : k ≤ m) :
    ∃ l, rankThreeChronologicalLetters ω m = rankThreeChronologicalLetters ω k ++ l := by
  induction m with
  | zero => simp [show k=0 by omega]
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact ⟨[],by simp⟩
    obtain ⟨l,hl⟩ := ih (Nat.le_of_lt_succ hk)
    exact ⟨l ++ List.ofFn (ω m).letters,by rw [rankThreeChronologicalLetters,hl,List.append_assoc]⟩

private theorem rankThreeChronologicalWord_prefix (ω : ℕ → RankThreeWord) {k m : ℕ} (hk : k ≤ m) :
    ∃ hk' : (rankThreeChronologicalLetters ω k).length ≤ (rankThreeChronologicalWord ω m).length,
      List.ofFn (fun i : Fin (rankThreeChronologicalLetters ω k).length ↦
        (rankThreeChronologicalWord ω m).letters ⟨i.val,i.isLt.trans_le hk'⟩) =
        rankThreeChronologicalLetters ω k := by
  obtain ⟨l,hl⟩ := rankThreeChronologicalLetters_prefix ω hk
  have h : (rankThreeChronologicalLetters ω k).length ≤ (rankThreeChronologicalWord ω m).length := by
    change _ ≤ (rankThreeChronologicalLetters ω m).length
    simp [hl]
  refine ⟨h,?_⟩
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_ofFn]
  have hi' : i < (rankThreeChronologicalLetters ω m).length := hj.trans_le h
  change (rankThreeChronologicalLetters ω m)[i] = _
  have hread := List.getElem_append_left (bs := l) (h' := by simpa only [← hl] using hi') hj
  simpa only [hl] using hread

/-- The physical time of the `k`th microscopic edge at resolution `N`. -/
@[expose] def rankThreeMicroEdge (N : ℕ) (k : ℕ) : ℝ := (k:ℝ)/N

private theorem strictMono_rankThreeMicroEdge {N : ℕ} (hN : 0 < N) {m : ℕ} :
    StrictMono (fun k : Fin (m+1) ↦ rankThreeMicroEdge N k.val) := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast (Fin.lt_def.mp hij)) (by exact_mod_cast hN)

/-- Raw cumulative count path obtained by placing all letters of each
bin in their chronological order inside that bin. -/
@[expose] def rankThreeChronologicalDriver (N m : ℕ) (ω : ℕ → RankThreeWord) (j : ℕ) : C(ℝ,ℝ) :=
  (rankThreeWordDriver (rankThreeChronologicalWord ω m) j).comp
    (rankThreeWordBinClock (fun k : Fin (m+1) ↦ rankThreeMicroEdge N k.val)
      (fun k : Fin m ↦ (ω k.val).length))

private theorem rankThreeChronologicalClock_edge {N m : ℕ} (hN : 0 < N) (ω : ℕ → RankThreeWord)
    (k : Fin (m+1)) :
    rankThreeWordBinClock (fun k : Fin (m+1) ↦ rankThreeMicroEdge N k.val)
      (fun k : Fin m ↦ (ω k.val).length) (rankThreeMicroEdge N k.val) =
      ((rankThreeChronologicalLetters ω k.val).length:ℝ) := by
  rw [rankThreeWordBinClock_edge _ _ (strictMono_rankThreeMicroEdge hN),length_rankThreeChronologicalLetters]
  push_cast
  change (∑ j : Fin m, if j.val < k.val then ((ω j.val).length:ℝ) else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j < k.val then ((ω j).length:ℝ) else 0)]
  rw [← sum_subset (range_mono (show k.val ≤ m by omega))]
  · exact sum_congr rfl fun b hb ↦ ite_eq_left (mem_range.mp hb)
  · intro b _ hbn
    exact ite_eq_right (fun h : b < k.val ↦ hbn (mem_range.mpr h))

theorem monotone_rankThreeChronologicalDriver {N : ℕ} (hN : 0 < N) (m : ℕ)
    (ω : ℕ → RankThreeWord) (j : ℕ) : Monotone (rankThreeChronologicalDriver N m ω j) :=
  (monotone_rankThreeWordDriver _ _).comp (monotone_rankThreeWordBinClock _ _
    (strictMono_rankThreeMicroEdge hN))

private theorem rankThreeWordDriver_prefix_count (w : RankThreeWord) (i : Fin 3) (k : ℕ)
    (hk : k ≤ w.length) :
    rankThreeWordDriver w i.val k =
      ((List.ofFn (fun j : Fin k ↦ w.letters ⟨j.val,j.isLt.trans_le hk⟩)).count i : ℝ) := by
  rw [rankThreeWordDriver_at_integer w _ _ hk,count_ofFn]
  push_cast
  simp only [Fin.val_inj]
  let f (j : ℕ) : ℝ := if hj : j < w.length then if w.letters ⟨j,hj⟩ = i then 1 else 0 else 0
  trans ∑ j ∈ range k, f j
  · have he : (∑ j : Fin w.length, if j.val < k ∧ w.letters j = i then (1:ℝ) else 0) =
        ∑ j : Fin w.length, if j.val < k then f j.val else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j.val < k <;> simp [f,hj,j.isLt]
    rw [he,Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j < k then f j else 0)]
    rw [← sum_subset (range_mono hk)]
    · exact sum_congr rfl fun j hj ↦ ite_eq_left (mem_range.mp hj)
    · intro j _ hNot
      exact ite_eq_right (fun h : j < k ↦ hNot (mem_range.mpr h))
  · rw [← Fin.sum_univ_eq_sum_range f]
    apply sum_congr rfl
    intro j _
    simp only [f,dite_eq_left (j.isLt.trans_le hk)]

/-- At a bin edge all chronological and aggregate counts are identical. -/
theorem rankThreeChronologicalDriver_edge {N m : ℕ} (hN : 0 < N) (ω : ℕ → RankThreeWord)
    (i : Fin 3) (k : Fin (m+1)) :
    rankThreeChronologicalDriver N m ω i.val (rankThreeMicroEdge N k.val) =
      (cumulativePoissonCells rankThreePoissonClockCell i k.val ω : ℝ) := by
  obtain ⟨hLen,hWord⟩ := rankThreeChronologicalWord_prefix ω (show k.val ≤ m by omega)
  rw [rankThreeChronologicalDriver,ContinuousMap.comp_apply,rankThreeChronologicalClock_edge hN,
    rankThreeWordDriver_prefix_count _ _ _ hLen,hWord,count_rankThreeChronologicalLetters]

theorem rankThreeChronologicalDriver_of_nonpos {N m : ℕ} (hN : 0 < N)
    (ω : ℕ → RankThreeWord) (j : ℕ) {t : ℝ} (ht : t ≤ 0) :
    rankThreeChronologicalDriver N m ω j t = 0 := by
  have he (b : Fin m) : 0 ≤ rankThreeMicroEdge N b.castSucc.val := by
    unfold rankThreeMicroEdge
    positivity
  have hDen (b : Fin m) : 0 < rankThreeMicroEdge N b.succ.val - rankThreeMicroEdge N b.castSucc.val :=
    sub_pos.mpr (strictMono_rankThreeMicroEdge hN Fin.castSucc_lt_succ)
  have hRamp (b : Fin m) : rankThreeUnitRamp ((t-rankThreeMicroEdge N b.castSucc.val) /
      (rankThreeMicroEdge N b.succ.val-rankThreeMicroEdge N b.castSucc.val)) = 0 := by
    rw [rankThreeUnitRamp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.trans (he b)))
      (hDen b).le),min_eq_right zero_le_one]
  rw [rankThreeChronologicalDriver,ContinuousMap.comp_apply,rankThreeWordBinClock]
  change rankThreeWordDriver _ _ (∑ b : Fin m, ((ω b.val).length:ℝ) * _) = 0
  simp only [hRamp,mul_zero,sum_const_zero,rankThreeWordDriver_zero]

/-- At a microscopic vertex the chronological ramp update equals the
actual insertion of every word through that vertex, in order. -/
theorem tropicalRankThreeUpdate_chronological_edge {N m : ℕ} (hN : 0 < N)
    (ω : ℕ → RankThreeWord) (x : RankThreeIntegralArray) (hx : x.Interlaces) (k : Fin (m+1)) :
    tropicalRankThreeUpdate x.toTropicalState (rankThreeChronologicalDriver N m ω)
      (rankThreeMicroEdge N k.val) =
      (rankThreeInsertWord x (rankThreeChronologicalLetters ω k.val)).toTropicalState := by
  obtain ⟨hLen,hWord⟩ := rankThreeChronologicalWord_prefix ω (show k.val ≤ m by omega)
  let clock := rankThreeWordBinClock (fun k : Fin (m+1) ↦ rankThreeMicroEdge N k.val)
      (fun k : Fin m ↦ (ω k.val).length)
  have h0 : clock 0 = 0 := by
    simpa [clock,rankThreeMicroEdge,rankThreeChronologicalLetters] using
      rankThreeChronologicalClock_edge hN ω (0 : Fin (m+1))
  have he := tropicalRankThreeUpdate_wordDriver_clock_prefix x hx (rankThreeChronologicalWord ω m) clock
    (monotone_rankThreeWordBinClock _ _ (strictMono_rankThreeMicroEdge hN)) h0 _ _ hLen
    (rankThreeChronologicalClock_edge hN ω k)
  rw [hWord] at he
  exact he

end HalfSpaceKPZ.Polymer
