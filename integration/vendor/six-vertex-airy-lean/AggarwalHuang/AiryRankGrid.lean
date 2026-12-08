import AggarwalHuang.AiryCells

/-!
# Recovering threshold counts from a finite occupancy grid

A cell is split according to which thresholds its values exceed.
Away from upper exits and pairs in the same grid interval, occupancy
therefore gives the exact number of points above every threshold.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

def gridThresholdSignature {J : Type*} [Fintype J] (s : J → ℝ) (x : ℝ) : Finset J :=
  Finset.univ.filter fun j => s j < x

@[simp]
theorem mem_gridThresholdSignature {J : Type*} [Fintype J] (s : J → ℝ) (x : ℝ) (j : J) :
    j ∈ gridThresholdSignature s x ↔ s j < x := by
  simp [gridThresholdSignature]

def rankGridCell {J : Type*} [Fintype J] (s : J → ℝ) (a : ℝ) (d : ℕ)
    (p : Fin (AiryCells.cellCount d) × Finset J) : Set ℝ :=
  AiryCells.cell a d p.1 ∩ {x | gridThresholdSignature s x = p.2}

theorem measurableSet_rankGridCell {J : Type*} [Fintype J]
    (s : J → ℝ) (a : ℝ) (d : ℕ) (p : Fin (AiryCells.cellCount d) × Finset J) :
    MeasurableSet (rankGridCell s a d p) := by
  classical
  have hS : {x | gridThresholdSignature s x = p.2} =
      (⋂ j ∈ p.2, Ioi (s j)) ∩ ⋂ j ∈ Finset.univ \ p.2, Iic (s j) := by
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,mem_iInter,mem_Ioi,mem_Iic,Finset.mem_sdiff,Finset.mem_univ,
      true_and]
    constructor
    · intro h
      constructor
      · intro j hj
        exact (mem_gridThresholdSignature s x j).mp (h.symm ▸ hj)
      · intro j hj
        exact le_of_not_gt fun hlt => hj (h ▸ (mem_gridThresholdSignature s x j).mpr hlt)
    · rintro ⟨h₁,h₂⟩
      ext j
      rw [mem_gridThresholdSignature]
      exact ⟨fun hlt => by_contra fun hnj => (not_lt_of_ge (h₂ j hnj)) hlt, h₁ j⟩
  rw [rankGridCell,hS]
  exact (AiryCells.measurableSet_cell a d p.1).inter
    ((MeasurableSet.biInter p.2.countable_toSet (fun _ _ => measurableSet_Ioi)).inter
      (MeasurableSet.biInter (Finset.univ \ p.2).countable_toSet (fun _ _ => measurableSet_Iic)))

theorem rankGridCell_subset_Ioi {J : Type*} [Fintype J]
    (s : J → ℝ) (a : ℝ) (d : ℕ) (p : Fin (AiryCells.cellCount d) × Finset J) :
    rankGridCell s a d p ⊆ Ioi a := fun _ hx => AiryCells.cell_subset_halfLine a d p.1 hx.1

def rankGridOccupied {L J : Type*} [Fintype J] [DecidableEq J]
    (x : L → ℝ) (s : J → ℝ) (a : ℝ) (d : ℕ) : Finset (Fin (AiryCells.cellCount d) × Finset J) := by
  classical
  exact Finset.univ.filter fun p => ∃ i, x i ∈ rankGridCell s a d p

theorem mem_rankGridOccupied {L J : Type*} [Fintype J] [DecidableEq J]
    (x : L → ℝ) (s : J → ℝ) (a : ℝ) (d : ℕ) (p : Fin (AiryCells.cellCount d) × Finset J) :
    p ∈ rankGridOccupied x s a d ↔ ∃ i, x i ∈ rankGridCell s a d p := by
  classical
  simp [rankGridOccupied]

def rankGridExcludedRegion {J : Type*} [Fintype J] [DecidableEq J]
    (s : J → ℝ) (a : ℝ) (d : ℕ) (S : Finset (Fin (AiryCells.cellCount d) × Finset J)) : Set ℝ :=
  ⋃ p ∈ Finset.univ \ S, rankGridCell s a d p

theorem measurableSet_rankGridExcludedRegion {J : Type*} [Fintype J] [DecidableEq J]
    (s : J → ℝ) (a : ℝ) (d : ℕ) (S : Finset (Fin (AiryCells.cellCount d) × Finset J)) :
    MeasurableSet (rankGridExcludedRegion s a d S) :=
  (Finset.univ \ S).measurableSet_biUnion fun p _ => measurableSet_rankGridCell s a d p

theorem rankGridExcludedRegion_subset_Ioi {J : Type*} [Fintype J] [DecidableEq J]
    (s : J → ℝ) (a : ℝ) (d : ℕ) (S : Finset (Fin (AiryCells.cellCount d) × Finset J)) :
    rankGridExcludedRegion s a d S ⊆ Ioi a := by
  intro y hy
  simp only [rankGridExcludedRegion,mem_iUnion,Finset.mem_sdiff,Finset.mem_univ,true_and] at hy
  obtain ⟨p,_,hp⟩ := hy
  exact rankGridCell_subset_Ioi s a d p hp

theorem rankGridOccupied_subset_iff_void {L J : Type*} [Fintype J] [DecidableEq J]
    (x : L → ℝ) (s : J → ℝ) (a : ℝ) (d : ℕ) (S : Finset (Fin (AiryCells.cellCount d) × Finset J)) :
    rankGridOccupied x s a d ⊆ S ↔ ∀ i, x i ∉ rankGridExcludedRegion s a d S := by
  constructor
  · intro h i hi
    simp only [rankGridExcludedRegion,mem_iUnion,Finset.mem_sdiff,Finset.mem_univ,true_and] at hi
    obtain ⟨p,hp,hi⟩ := hi
    exact hp (h ((mem_rankGridOccupied x s a d p).mpr ⟨i,hi⟩))
  · intro h p hp
    by_contra hp'
    obtain ⟨i,hi⟩ := (mem_rankGridOccupied x s a d p).mp hp
    apply h i
    simp only [rankGridExcludedRegion,mem_iUnion,Finset.mem_sdiff,Finset.mem_univ,true_and]
    exact ⟨p,hp',hi⟩

/-- The finite occupied grid counts exactly the labels above a
threshold whenever all high points are covered and each cell has
at most one label. -/
theorem rankGridCount_eq_countAbove {L J : Type*} [Fintype J] [DecidableEq J]
    (x : L → ℝ) (s : J → ℝ) (a : ℝ) (d : ℕ)
    (hCap : ∀ i, x i ≤ a+((d:ℝ)+1))
    (hPairs : ∀ k : Fin (AiryCells.cellCount d), ∀ i j,
      x i ∈ AiryCells.cell a d k → x j ∈ AiryCells.cell a d k → i = j)
    (j : J) (ha : a ≤ s j) :
    ((rankGridOccupied x s a d).filter fun p => j ∈ p.2).card =
      Nat.card {i : L // s j < x i} := by
  classical
  let P := (rankGridOccupied x s a d).filter fun p => j ∈ p.2
  have hCell (i : {i : L // s j < x i}) :
      ∃ k : Fin (AiryCells.cellCount d), x i.val ∈ AiryCells.cell a d k :=
    AiryCells.exists_mem_cell_iff.mpr ⟨ha.trans_lt i.property,hCap i.val⟩
  let k (i : {i : L // s j < x i}) := Classical.choose (hCell i)
  have hK (i : {i : L // s j < x i}) : x i.val ∈ AiryCells.cell a d (k i) :=
    Classical.choose_spec (hCell i)
  let F (i : {i : L // s j < x i}) : P :=
    ⟨(k i,gridThresholdSignature s (x i.val)), by
      apply Finset.mem_filter.mpr
      refine ⟨(mem_rankGridOccupied _ _ _ _ _).mpr ⟨i.val,hK i,rfl⟩,?_⟩
      exact (mem_gridThresholdSignature s (x i.val) j).mpr i.property⟩
  have hinj : Function.Injective F := by
    intro i l he
    have hk : k i = k l := congrArg (fun p : P => p.val.1) he
    apply Subtype.ext
    exact hPairs (k i) i.val l.val (hK i) (hk.symm ▸ hK l)
  have hsurj : Function.Surjective F := by
    intro p
    have hP := Finset.mem_filter.mp p.property
    obtain ⟨i,hi⟩ := (mem_rankGridOccupied x s a d _).mp hP.1
    have hAbove : s j < x i := by
      rw [← mem_gridThresholdSignature]
      exact hi.2.symm ▸ hP.2
    let i' : {i : L // s j < x i} := ⟨i,hAbove⟩
    have hk : k i' = p.val.1 := by
      by_contra hn
      exact Set.disjoint_left.mp (AiryCells.pairwise_disjoint_cells a d hn) (hK i') hi.1
    exact ⟨i',Subtype.ext (Prod.ext hk hi.2)⟩
  have h := Nat.card_congr (Equiv.ofBijective F ⟨hinj,hsurj⟩)
  rw [Nat.card_eq_fintype_card (α := ↥P),Fintype.card_coe] at h
  exact h.symm

end

end AggarwalHuang
