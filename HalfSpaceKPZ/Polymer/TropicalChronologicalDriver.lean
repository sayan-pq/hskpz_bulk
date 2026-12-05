module

public import HalfSpaceKPZ.Polymer.TropicalPoissonWordBlocks
public import HalfSpaceKPZ.Polymer.TropicalRankThreeWordRealization

/-! # Chronological Poisson driver paths for arbitrary finite alphabets -/

noncomputable section
public section

open Finset MeasureTheory Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

variable {d : ℕ}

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
@[expose] def tropicalWordLetter (w : TropicalWord d) (k : ℕ) : Fin (d+1) :=
  if hk : k<w.length then w.letters ⟨k,hk⟩ else 0

/-- Polygonal cumulative raw input counts. Each unit interval contains
one letter ramp. The extension after the observed word only uses line zero. -/
@[expose] def tropicalWordDriver (w : TropicalWord d) (j : ℕ) : C(ℝ,ℝ) := by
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

theorem tropicalWordDriver_zero (w : TropicalWord d) (j : ℕ) : tropicalWordDriver w j 0 = 0 := by
  unfold tropicalWordDriver
  have hs (i : Fin w.length) : rankThreeUnitRamp ((0:ℝ)-i.val) = 0 := by
    rw [rankThreeUnitRamp,max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg i.val)),min_eq_right zero_le_one]
  simp only [ContinuousMap.coe_mk,hs,ite_self,sum_const_zero,zero_add]
  have ht : max (0:ℝ) (0-w.length) = 0 := max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg w.length))
  rw [ht,ite_self]

theorem monotone_tropicalWordDriver (w : TropicalWord d) (j : ℕ) : Monotone (tropicalWordDriver w j) := by
  intro s t h
  unfold tropicalWordDriver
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
theorem tropicalWordDriver_unitStep (w : TropicalWord d) (k j : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    tropicalWordDriver w j (k+t)-tropicalWordDriver w j k =
      if j=(tropicalWordLetter w k:ℕ) then t else 0 := by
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
    rw [hG,add_zero,tropicalWordLetter,dite_eq_left hk,Finset.sum_eq_single i]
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
    rw [hSum,zero_add,tropicalWordLetter,dite_eq_right hk]
    unfold G
    rw [max_eq_right (by linarith only [hL,ht.1]),max_eq_right (by linarith only [hL])]
    change ((if j=0 then (k:ℝ)+t-w.length else 0)-(if j=0 then (k:ℝ)-w.length else 0)) =
      if j=0 then t else 0
    split_ifs <;> ring

/-- Cumulative counts at an integer prefix time. -/
theorem tropicalWordDriver_at_integer (w : TropicalWord d) (j k : ℕ) (hk : k≤w.length) :
    tropicalWordDriver w j k = ∑ i : Fin w.length, if i.val<k ∧ (w.letters i:ℕ)=j then 1 else 0 := by
  have hEnd : (k:ℝ)≤w.length := by exact_mod_cast hk
  have hUnit (i : Fin w.length) : rankThreeUnitRamp ((k:ℝ)-i.val) = if i.val<k then 1 else 0 := by
    unfold rankThreeUnitRamp
    by_cases h : i.val<k
    · have hCast : (i.val:ℝ)+1≤k := by exact_mod_cast (Nat.succ_le_of_lt h)
      have hOne : 1≤(k:ℝ)-i.val := by linarith only [hCast]
      rw [max_eq_right (zero_le_one.trans hOne),min_eq_left hOne,ite_eq_left h]
    · rw [max_eq_left (sub_nonpos.mpr (by exact_mod_cast not_lt.mp h)),min_eq_right zero_le_one,ite_eq_right h]
  unfold tropicalWordDriver
  simp only [ContinuousMap.coe_mk,max_eq_left (sub_nonpos.mpr hEnd),ite_self,add_zero,hUnit]
  apply sum_congr rfl
  intro i _
  by_cases h₀ : i.val<k <;> by_cases h₁ : (w.letters i:ℕ)=j <;> simp [h₀,h₁]

@[expose] def tropicalChronologicalWord (ω : ℕ → TropicalWord d) (k : ℕ) : TropicalWord d :=
  ⟨(tropicalChronologicalLetters ω k).length,(tropicalChronologicalLetters ω k).get⟩

theorem length_tropicalChronologicalLetters (ω : ℕ → TropicalWord d) (k : ℕ) :
    (tropicalChronologicalLetters ω k).length = ∑ j ∈ range k, (ω j).length := by
  induction k with
  | zero => simp [tropicalChronologicalLetters]
  | succ k ih => simp [tropicalChronologicalLetters, ih, sum_range_succ]

private theorem count_ofFn {n : ℕ} (f : Fin n → Fin (d+1)) (i : Fin (d+1)) :
    (List.ofFn f).count i = ∑ j, if f j = i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last,List.count_append,Fin.sum_univ_castSucc,ih]
    by_cases h : f (Fin.last n) = i
    · simp [h]
    · simp [h]

private theorem count_word_letters (w : TropicalWord d) (i : Fin (d+1)) :
    (List.ofFn w.letters).count i = tropicalWordCounts w i := by
  rw [tropicalWordCounts,Finset.card_filter]
  exact count_ofFn _ _

theorem count_tropicalChronologicalLetters (ω : ℕ → TropicalWord d) (i : Fin (d+1)) (k : ℕ) :
    (tropicalChronologicalLetters ω k).count i = cumulativePoissonCells tropicalPoissonClockCell i k ω := by
  induction k with
  | zero => simp [tropicalChronologicalLetters,cumulativePoissonCells]
  | succ k ih =>
    simp only [tropicalChronologicalLetters,List.count_append,ih,count_word_letters]
    rw [cumulativePoissonCells,cumulativePoissonCells,sum_range_succ]
    rfl

private theorem tropicalChronologicalLetters_prefix (ω : ℕ → TropicalWord d) {k m : ℕ} (hk : k ≤ m) :
    ∃ l, tropicalChronologicalLetters ω m = tropicalChronologicalLetters ω k ++ l := by
  induction m with
  | zero => simp [show k=0 by omega]
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact ⟨[],by simp⟩
    obtain ⟨l,hl⟩ := ih (Nat.le_of_lt_succ hk)
    exact ⟨l ++ List.ofFn (ω m).letters,by rw [tropicalChronologicalLetters,hl,List.append_assoc]⟩

theorem tropicalChronologicalWord_prefix (ω : ℕ → TropicalWord d) {k m : ℕ} (hk : k ≤ m) :
    ∃ hk' : (tropicalChronologicalLetters ω k).length ≤ (tropicalChronologicalWord ω m).length,
      List.ofFn (fun i : Fin (tropicalChronologicalLetters ω k).length ↦
        (tropicalChronologicalWord ω m).letters ⟨i.val,i.isLt.trans_le hk'⟩) =
        tropicalChronologicalLetters ω k := by
  obtain ⟨l,hl⟩ := tropicalChronologicalLetters_prefix ω hk
  have h : (tropicalChronologicalLetters ω k).length ≤ (tropicalChronologicalWord ω m).length := by
    change _ ≤ (tropicalChronologicalLetters ω m).length
    simp [hl]
  refine ⟨h,?_⟩
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_ofFn]
  have hi' : i < (tropicalChronologicalLetters ω m).length := hj.trans_le h
  change (tropicalChronologicalLetters ω m)[i] = _
  have hread := List.getElem_append_left (bs := l) (h' := by simpa only [← hl] using hi') hj
  simpa only [hl] using hread

/-- The physical time of the `k`th microscopic edge at resolution `N`. -/
@[expose] def tropicalMicroEdge (N : ℕ) (k : ℕ) : ℝ := (k:ℝ)/N

theorem strictMono_tropicalMicroEdge {N : ℕ} (hN : 0 < N) {m : ℕ} :
    StrictMono (fun k : Fin (m+1) ↦ tropicalMicroEdge N k.val) := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast (Fin.lt_def.mp hij)) (by exact_mod_cast hN)

/-- Spread the letters of each microscopic bin uniformly in its time
interval, keeping the chronological clock constant on empty bins. -/
@[expose] def tropicalChronologicalClock (N m : ℕ) (ω : ℕ → TropicalWord d) : C(ℝ,ℝ) :=
  rankThreeWordBinClock (fun k : Fin (m+1) ↦ tropicalMicroEdge N k.val)
    (fun k : Fin m ↦ (ω k.val).length)

theorem monotone_tropicalChronologicalClock {N : ℕ} (hN : 0<N) (m : ℕ)
    (ω : ℕ → TropicalWord d) : Monotone (tropicalChronologicalClock N m ω) :=
  monotone_rankThreeWordBinClock _ _ (strictMono_tropicalMicroEdge hN)

/-- Raw cumulative count path obtained by placing all letters of each
bin in their chronological order inside that bin. -/
@[expose] def tropicalChronologicalDriver (N m : ℕ) (ω : ℕ → TropicalWord d) (j : ℕ) : C(ℝ,ℝ) :=
  (tropicalWordDriver (tropicalChronologicalWord ω m) j).comp
    (tropicalChronologicalClock N m ω)

theorem tropicalChronologicalClock_edge {N m : ℕ} (hN : 0 < N) (ω : ℕ → TropicalWord d)
    (k : Fin (m+1)) :
    tropicalChronologicalClock N m ω (tropicalMicroEdge N k.val) =
      ((tropicalChronologicalLetters ω k.val).length:ℝ) := by
  rw [tropicalChronologicalClock,rankThreeWordBinClock_edge _ _ (strictMono_tropicalMicroEdge hN),length_tropicalChronologicalLetters]
  push_cast
  change (∑ j : Fin m, if j.val < k.val then ((ω j.val).length:ℝ) else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j < k.val then ((ω j).length:ℝ) else 0)]
  rw [← sum_subset (range_mono (show k.val ≤ m by omega))]
  · exact sum_congr rfl fun b hb ↦ ite_eq_left (mem_range.mp hb)
  · intro b _ hbn
    exact ite_eq_right (fun h : b < k.val ↦ hbn (mem_range.mpr h))

theorem monotone_tropicalChronologicalDriver {N : ℕ} (hN : 0 < N) (m : ℕ)
    (ω : ℕ → TropicalWord d) (j : ℕ) : Monotone (tropicalChronologicalDriver N m ω j) :=
  (monotone_tropicalWordDriver _ _).comp (monotone_tropicalChronologicalClock hN m ω)

private theorem tropicalWordDriver_prefix_count (w : TropicalWord d) (i : Fin (d+1)) (k : ℕ)
    (hk : k ≤ w.length) :
    tropicalWordDriver w i.val k =
      ((List.ofFn (fun j : Fin k ↦ w.letters ⟨j.val,j.isLt.trans_le hk⟩)).count i : ℝ) := by
  rw [tropicalWordDriver_at_integer w _ _ hk,count_ofFn]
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
theorem tropicalChronologicalDriver_edge {N m : ℕ} (hN : 0 < N) (ω : ℕ → TropicalWord d)
    (i : Fin (d+1)) (k : Fin (m+1)) :
    tropicalChronologicalDriver N m ω i.val (tropicalMicroEdge N k.val) =
      (cumulativePoissonCells tropicalPoissonClockCell i k.val ω : ℝ) := by
  obtain ⟨hLen,hWord⟩ := tropicalChronologicalWord_prefix ω (show k.val ≤ m by omega)
  rw [tropicalChronologicalDriver,ContinuousMap.comp_apply,tropicalChronologicalClock_edge hN,
    tropicalWordDriver_prefix_count _ _ _ hLen,hWord,count_tropicalChronologicalLetters]

theorem tropicalChronologicalDriver_of_nonpos {N m : ℕ} (hN : 0 < N)
    (ω : ℕ → TropicalWord d) (j : ℕ) {t : ℝ} (ht : t ≤ 0) :
    tropicalChronologicalDriver N m ω j t = 0 := by
  have he (b : Fin m) : 0 ≤ tropicalMicroEdge N b.castSucc.val := by
    unfold tropicalMicroEdge
    positivity
  have hDen (b : Fin m) : 0 < tropicalMicroEdge N b.succ.val - tropicalMicroEdge N b.castSucc.val :=
    sub_pos.mpr (strictMono_tropicalMicroEdge hN Fin.castSucc_lt_succ)
  have hRamp (b : Fin m) : rankThreeUnitRamp ((t-tropicalMicroEdge N b.castSucc.val) /
      (tropicalMicroEdge N b.succ.val-tropicalMicroEdge N b.castSucc.val)) = 0 := by
    rw [rankThreeUnitRamp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.trans (he b)))
      (hDen b).le),min_eq_right zero_le_one]
  rw [tropicalChronologicalDriver,ContinuousMap.comp_apply,tropicalChronologicalClock,rankThreeWordBinClock]
  change tropicalWordDriver _ _ (∑ b : Fin m, ((ω b.val).length:ℝ) * _) = 0
  simp only [hRamp,mul_zero,sum_const_zero,tropicalWordDriver_zero]

local instance : MeasurableSpace (List (Fin (d+1))) := ⊤
local instance : DiscreteMeasurableSpace (List (Fin (d+1))) := ⟨fun _ ↦ trivial⟩

/-- Center the chronological count path by the shared clock and divide
by the diffusive standard deviation. The raw horizon is `m/N`. -/
@[expose] def tropicalCenteredChronologicalDriver (N m : ℕ) (ω : ℕ → TropicalWord d) :
    C(Fin (d+1) × ℝ, ℝ) :=
  ⟨fun p ↦ (tropicalChronologicalDriver N m ω p.1.val p.2 - (N:ℝ)*max 0 p.2)/Real.sqrt N,by
    rw [continuous_prod_of_discrete_left]
    intro i
    exact ((tropicalChronologicalDriver N m ω i.val).continuous.sub
      (continuous_const.mul (continuous_const.max continuous_id))).div_const _⟩

theorem measurable_tropicalChronologicalLetters (k : ℕ) :
    Measurable (fun ω : ℕ → TropicalWord d ↦ tropicalChronologicalLetters ω k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hW : Measurable (fun ω : ℕ → TropicalWord d ↦ List.ofFn (ω k).letters) :=
      (Measurable.of_discrete : Measurable (fun w : TropicalWord d ↦ List.ofFn w.letters)).comp
        (measurable_pi_apply k)
    exact (Measurable.of_discrete : Measurable (fun p : List (Fin (d+1)) × List (Fin (d+1)) ↦ p.1 ++ p.2)).comp
      (ih.prodMk hW)

/-- The chronological path depends measurably on the word coordinates. -/
theorem measurable_tropicalCenteredChronologicalDriver (N m : ℕ) :
    Measurable (tropicalCenteredChronologicalDriver (d := d) N m) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro p
  have mWord : Measurable (fun ω : ℕ → TropicalWord d ↦ tropicalChronologicalWord ω m) :=
    (Measurable.of_discrete : Measurable (fun l : List (Fin (d+1)) ↦ (⟨l.length,l.get⟩ : TropicalWord d))).comp
      (measurable_tropicalChronologicalLetters m)
  have mEval : Measurable (fun a : TropicalWord d × ℝ ↦ tropicalWordDriver a.1 p.1.val a.2) := by
    let : TopologicalSpace (TropicalWord d) := ⊥
    let : DiscreteTopology (TropicalWord d) := ⟨rfl⟩
    let : BorelSpace (TropicalWord d) := ⟨borel_eq_top_of_discrete.symm⟩
    apply Continuous.measurable
    show Continuous (fun a : TropicalWord d × ℝ ↦ tropicalWordDriver a.1 p.1.val a.2)
    rw [continuous_prod_of_discrete_left]
    intro w
    exact (tropicalWordDriver w p.1.val).continuous
  have mClock : Measurable (fun ω : ℕ → TropicalWord d ↦
      tropicalChronologicalClock N m ω p.2) := by
    change Measurable (fun ω : ℕ → TropicalWord d ↦ ∑ k : Fin m, ((ω k.val).length:ℝ) * _)
    exact Finset.measurable_sum _ fun k _ ↦
      (((Measurable.of_discrete : Measurable (fun w : TropicalWord d ↦ (w.length:ℝ))).comp
        (measurable_pi_apply k.val)).mul_const _)
  exact ((mEval.comp (mWord.prodMk mClock)).sub_const _).div_const _

/-- The chronological and cumulative-count interpolations have the same
negative-time extension. -/
theorem tropicalCenteredChronologicalDriver_eq_polygonal_of_nonpos
    {N m : ℕ} (hN : 0 < N) (ω : ℕ → TropicalWord d) (i : Fin (d+1)) {t : ℝ} (ht : t ≤ 0) :
    tropicalCenteredChronologicalDriver N m ω (i,t) =
      poissonCenteredRankedDriver N (cumulativePoissonCells tropicalPoissonClockCell) ω (i,t) := by
  change (tropicalChronologicalDriver N m ω i.val t - (N:ℝ)*max 0 t)/Real.sqrt N =
    poissonCenteredPolygonal N (cumulativePoissonCells tropicalPoissonClockCell i) (max 0 t) ω
  rw [tropicalChronologicalDriver_of_nonpos hN ω i.val ht,max_eq_left ht,mul_zero,sub_zero,zero_div]
  simp [poissonCenteredPolygonal,linearInterpolate,poissonCenteredGrid,cumulativePoissonCells]

/-- On one physical microbin the order in which the letters are laid out
changes the line by at most the number of its letters divided by `√N`. -/
theorem abs_sub_tropicalCenteredChronologicalDriver_le_cell {N m : ℕ} (hN : 0 < N)
    (ω : ℕ → TropicalWord d) (i : Fin (d+1)) (k : Fin m) {t : ℝ}
    (ht : t ∈ Icc (tropicalMicroEdge N k.val) (tropicalMicroEdge N (k.val+1))) :
    |tropicalCenteredChronologicalDriver N m ω (i,t) -
      poissonCenteredRankedDriver N (cumulativePoissonCells tropicalPoissonClockCell) ω (i,t)| ≤
      (tropicalPoissonClockCell (i,k.val) ω:ℝ)/Real.sqrt N := by
  let a := tropicalMicroEdge N k.val
  let b := tropicalMicroEdge N (k.val+1)
  let Z := cumulativePoissonCells tropicalPoissonClockCell i
  let d : ℝ := tropicalPoissonClockCell (i,k.val) ω
  let g (s : ℝ) := (Z k.val ω:ℝ) + ((N:ℝ)*s-k.val)*d
  let f := tropicalChronologicalDriver N m ω i.val
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hA : (N:ℝ)*a = k.val := by unfold a tropicalMicroEdge; field_simp
  have hB : (N:ℝ)*b = (k.val:ℝ)+1 := by
    unfold b tropicalMicroEdge
    push_cast
    field_simp
  have ht0 : 0 ≤ t := (show 0 ≤ a by unfold a tropicalMicroEdge; positivity).trans ht.1
  have hNT : (N:ℝ)*t ∈ Icc ((k.val:ℤ):ℝ) (((k.val:ℤ):ℝ)+1) := by
    push_cast
    exact ⟨hA ▸ mul_le_mul_of_nonneg_left ht.1 hN'.le,hB ▸ mul_le_mul_of_nonneg_left ht.2 hN'.le⟩
  have hStep : (Z (k.val+1) ω:ℝ) = Z k.val ω + d := by
    simp [Z,d,cumulativePoissonCells,sum_range_succ,Nat.cast_add]
  have hFa : f a = Z k.val ω := tropicalChronologicalDriver_edge hN ω i k.castSucc
  have hFb : f b = Z (k.val+1) ω := tropicalChronologicalDriver_edge hN ω i k.succ
  have hGa : g a = Z k.val ω := by simp [g,hA]
  have hGb : g b = Z (k.val+1) ω := by rw [hStep]; simp [g,hB]
  have hg : Monotone g := by
    intro s v hsv
    unfold g
    gcongr
  have hAbs := abs_sub_le_binIncrement ht ((monotone_tropicalChronologicalDriver hN m ω i.val).monotoneOn _)
    (hg.monotoneOn _) (hFa.trans hGa.symm) (hFb.trans hGb.symm)
  have hPoly : poissonCenteredPolygonal N Z t ω = (g t - (N:ℝ)*t)/Real.sqrt N := by
    rw [poissonCenteredPolygonal,linearInterpolate_of_mem _ (k.val:ℤ) hNT]
    simp only [poissonCenteredGrid,Int.toNat_natCast,← Int.natCast_succ,Int.cast_natCast]
    rw [hStep]
    push_cast
    unfold g
    ring
  change |(f t - (N:ℝ)*max 0 t)/Real.sqrt N -
    poissonCenteredPolygonal N Z (max 0 t) ω| ≤ d/Real.sqrt N
  rw [max_eq_right ht0,hPoly,← sub_div,sub_sub_sub_cancel_right,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact hAbs.trans_eq (by rw [hFb,hFa,hStep,add_sub_cancel_left])

end HalfSpaceKPZ.Polymer
