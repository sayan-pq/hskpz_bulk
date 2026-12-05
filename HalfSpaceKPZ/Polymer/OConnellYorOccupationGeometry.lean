module

public import HalfSpaceKPZ.Polymer.OConnellYorBridgeOccupation
public import HalfSpaceKPZ.Polymer.OConnellYorOrderedOverlap

/-! # Identifying simultaneous occupied strips with cumulative jump counts -/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem oyPathTimes_first {k : ℕ} (s t : ℝ) (u : Fin k → ℝ) :
    oyPathTimes s t u 0 = s := by
  simp [oyPathTimes]

private theorem oyPathTimes_final {k : ℕ} (s t : ℝ) (u : Fin k → ℝ) :
    oyPathTimes s t u (Fin.last (k+1)) = t := by
  rw [← Fin.succ_last]
  simp [oyPathTimes]

/-- A cut strictly between the endpoints and distinct from all jump times
lies in the open holding interval of a unique line. -/
theorem exists_oyHoldingInterval {k : ℕ} {s t q : ℝ} {u : Fin k → ℝ}
    (hq : q ∈ Ioo s t) (hNo : ∀ j, oyPathTimes s t u j ≠ q) :
    ∃ j : Fin (k+1), q ∈ Ioo (oyPathTimes s t u j.castSucc) (oyPathTimes s t u j.succ) := by
  let p := oyPathTimes s t u
  let S := univ.filter (fun i : Fin (k+2) ↦ q ≤ p i)
  have hlast : Fin.last (k+1) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change q ≤ oyPathTimes s t u (Fin.last (k+1))
    rw [oyPathTimes_final]
    exact hq.2.le
  let i := S.min' ⟨_,hlast⟩
  have hi : i ∈ S := min'_mem _ _
  have hiq : q ≤ p i := (mem_filter.mp hi).2
  have hi0 : i ≠ 0 := by
    intro he
    rw [he,show p 0 = s from oyPathTimes_first s t u] at hiq
    exact (not_le_of_gt hq.1) hiq
  let j : Fin (k+1) := i.pred hi0
  have hsucc : j.succ = i := by simp [j]
  have hBefore : p j.castSucc < q := by
    by_contra! h
    have hh : i ≤ j.castSucc := S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hlt : j.castSucc < i := by rw [← hsucc]; exact j.castSucc_lt_succ
    exact (not_le_of_gt hlt) hh
  exact ⟨j,hBefore,hsucc.symm ▸ hiq.lt_of_ne (Ne.symm (hNo i))⟩

private theorem oyLeftJumpCount_start {k : ℕ} {s t : ℝ} {u : Fin k → ℝ}
    (hu : u ∈ oyJumpSimplex k s t) : oyLeftJumpCount u s = 0 := by
  have h : univ.filter (fun i ↦ u i < s) = ∅ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact (not_lt_of_ge (hu.2 i).1.le)
  simp [oyLeftJumpCount,h]

private theorem oyLeftJumpCount_end {k : ℕ} {s t : ℝ} {u : Fin k → ℝ}
    (hu : u ∈ oyJumpSimplex k s t) : oyLeftJumpCount u t = k := by
  have h : (Finset.univ.filter (fun i ↦ u i < t)) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ ↦ (hu.2 i).2)
  simp [oyLeftJumpCount,h]

theorem monotone_oyLeftJumpCount {k : ℕ} (u : Fin k → ℝ) : Monotone (oyLeftJumpCount u) := by
  intro q r hqr
  apply Finset.card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans_le hqr⟩

/-- At an interior cut avoiding jump times, the line indicator is one
on the strip at cumulative descent equal to the number of jumps so far. -/
theorem oyWickPathIndicator_eq_of_cut (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hst : s < t) {u : Fin k → ℝ} (hu : u ∈ oyJumpSimplex k s t)
    (z : ℝ × ℝ) (hq : z.2 ∈ Ioo s t) (hNo : ∀ j, oyPathTimes s t u j ≠ z.2) :
    oyWickPathIndicator β base k s t (u,z) =
      if ⌊z.1⌋ = ((base+(k-oyLeftJumpCount u z.2):ℕ):ℤ) then β else 0 := by
  obtain ⟨j,hj⟩ := exists_oyHoldingInterval hq hNo
  have hCount := (oyLeftJumpCount_of_line hst hu hj).1
  have hRow (i : Fin (k+1)) :
      z ∈ oySpatialStrip (base+(k-i.val)) ×ˢ
        Ioc (oyPathTimes s t u i.castSucc) (oyPathTimes s t u i.succ) → i = j := by
    intro hh
    have hOpen : z.2 ∈ Ioo (oyPathTimes s t u i.castSucc) (oyPathTimes s t u i.succ) :=
      ⟨hh.2.1,hh.2.2.lt_of_ne (Ne.symm (hNo i.succ))⟩
    exact Fin.ext ((oyLeftJumpCount_of_line hst hu hOpen).1.symm.trans hCount)
  have hFloor : z.1 ∈ oySpatialStrip (base+(k-j.val)) ↔ ⌊z.1⌋ = ((base+(k-j.val):ℕ):ℤ) := by
    rw [Int.floor_eq_iff,Int.cast_natCast]
    rfl
  unfold oyWickPathIndicator
  rw [sum_eq_single j,hCount]
  · by_cases h : z.1 ∈ oySpatialStrip (base+(k-j.val))
    · have hz : z ∈ oySpatialStrip (base+(k-j.val)) ×ˢ
          Ioc (oyPathTimes s t u j.castSucc) (oyPathTimes s t u j.succ) := ⟨h,hj.1,hj.2.le⟩
      rw [indicator_of_mem hz,ite_eq_left (hFloor.mp h),mul_one]
    · have hz : z ∉ oySpatialStrip (base+(k-j.val)) ×ˢ
          Ioc (oyPathTimes s t u j.castSucc) (oyPathTimes s t u j.succ) := fun hz ↦ h hz.1
      rw [indicator_of_notMem hz,ite_eq_right (fun hf ↦ h (hFloor.mpr hf)),mul_zero]
  · exact fun i _ hi ↦ indicator_of_notMem (fun hz ↦ hi (hRow i hz)) _
  · simp

theorem oyWickPathIndicator_zero_of_outside_time (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hst : s < t) {u : Fin k → ℝ} (hu : u ∈ oyJumpSimplex k s t)
    (z : ℝ × ℝ) (hq : z.2 ∉ Ioc s t) :
    oyWickPathIndicator β base k s t (u,z) = 0 := by
  let p := oyPathTimes s t u
  have hp : Monotone p := (oyPathTimes_strictMono_of_mem hst hu).monotone
  unfold oyWickPathIndicator
  have hAll (i : Fin (k+1)) : (oySpatialStrip (base+(k-i.val)) ×ˢ
      Ioc (oyPathTimes s t u i.castSucc) (oyPathTimes s t u i.succ)).indicator (fun _ ↦ (1:ℝ)) z = 0 := by
    apply indicator_of_notMem
    intro hz
    have hLow : p 0 ≤ p i.castSucc := hp (Fin.zero_le _)
    have hHigh : p i.succ ≤ p (Fin.last (k+1)) := hp (Fin.le_last _)
    rw [show p 0 = s from oyPathTimes_first s t u] at hLow
    rw [show p (Fin.last (k+1)) = t from oyPathTimes_final s t u] at hHigh
    exact hq ⟨hLow.trans_lt hz.2.1,hz.2.2.trans hHigh⟩
  rw [sum_eq_zero (fun j _ ↦ hAll j),mul_zero]

/-- Adjacent differences of a decreasing raw rank vector. -/
@[expose] def oyRankGapCounts {m : ℕ} (ρ : Fin (m+2) → ℤ) (i : Fin (m+1)) : ℕ :=
  (ρ i.castSucc-ρ i.succ).toNat

theorem sum_oyRankGapCounts {m : ℕ} {ρ : Fin (m+2) → ℤ} (hρ : Antitone ρ)
    {k : ℕ} (hK : ρ 0-ρ (Fin.last (m+1)) = (k:ℤ)) :
    (∑ i, oyRankGapCounts ρ i) = k := by
  have hCast (i : Fin (m+1)) : (oyRankGapCounts ρ i:ℤ) = ρ i.castSucc-ρ i.succ :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hρ i.castSucc_le_succ))
  have h : (∑ i : Fin (m+1), (ρ i.castSucc-ρ i.succ)) = ρ 0-ρ (Fin.last (m+1)) := by
    have h₁ := Fin.sum_univ_succ ρ
    have h₂ := Fin.sum_univ_castSucc ρ
    rw [sum_sub_distrib]
    linarith
  exact_mod_cast (show ((∑ i, oyRankGapCounts ρ i : ℕ):ℤ) = (k:ℤ) by
    rw [Nat.cast_sum]
    simp_rw [hCast,h,hK])

/-- Along an admissible rank grid, the condition that every rank agrees
with the path is equivalent to prescribing all successive gap counts. -/
theorem oy_rank_match_iff_gap_counts {m k : ℕ} (τ : Fin (m+2) → ℝ) (hτ : StrictMono τ)
    (ρ : Fin (m+2) → ℤ) (hρ : Antitone ρ)
    {u : Fin k → ℝ} (hu : u ∈ oyJumpSimplex k (τ 0) (τ (Fin.last (m+1))))
    (hNo : ∀ i j, u j ≠ τ i) (hTop : ρ 0 = ρ (Fin.last (m+1))+(k:ℤ)) :
    (∀ i, ρ i = ρ 0-(oyLeftJumpCount u (τ i):ℤ)) ↔
      ∀ i : Fin (m+1),
        (univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card =
          oyRankGapCounts ρ i := by
  have hG (i : Fin (m+1)) :
      (univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card =
        oyLeftJumpCount u (τ i.succ)-oyLeftJumpCount u (τ i.castSucc) :=
    gapCount_eq_sub_oyLeftJumpCount u (hτ.monotone i.castSucc_le_succ) (hNo i.castSucc)
  constructor
  · intro h i
    rw [hG,oyRankGapCounts,h i.castSucc,h i.succ]
    omega
  · intro h i
    induction i using Fin.induction with
    | zero => rw [oyLeftJumpCount_start hu,Nat.cast_zero,sub_zero]
    | succ j ih =>
      have hh := h j
      rw [hG,oyRankGapCounts] at hh
      have hr := hρ j.castSucc_le_succ
      have ha := monotone_oyLeftJumpCount u (hτ.monotone j.castSucc_le_succ)
      omega

/-- It suffices to match the occupied ranks at the internal cuts, since
the endpoint ranks already specify the initial and total jump counts. -/
theorem oy_rank_match_internal_iff {m k : ℕ} (τ : Fin (m+2) → ℝ)
    (ρ : Fin (m+2) → ℤ) {u : Fin k → ℝ} (hu : u ∈ oyJumpSimplex k (τ 0) (τ (Fin.last (m+1))))
    (hTop : ρ 0 = ρ (Fin.last (m+1))+(k:ℤ)) :
    (∀ i : Fin m, ρ i.castSucc.succ = ρ 0-(oyLeftJumpCount u (τ i.castSucc.succ):ℤ)) ↔
      ∀ i, ρ i = ρ 0-(oyLeftJumpCount u (τ i):ℤ) := by
  refine ⟨fun h i ↦ ?_,fun h i ↦ h _⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [oyLeftJumpCount_start hu,Nat.cast_zero,sub_zero]
  · refine Fin.lastCases ?_ (fun j ↦ h j) j
    rw [Fin.succ_last,oyLeftJumpCount_end hu]
    change ρ (Fin.last (m+1)) = ρ 0-(k:ℤ)
    rw [hTop,add_sub_cancel_right]

end HalfSpaceKPZ.Polymer
