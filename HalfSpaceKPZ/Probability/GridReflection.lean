module

public import HalfSpaceKPZ.Probability.BrownianReflection
import Mathlib.Data.Nat.Find

/-! # Brownian reflection at a first crossing on a deterministic time grid -/

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- Gluing measure-preserving transformations along a countable measurable partition
preserves the measure when each transformation preserves its own partition cell. -/
theorem measurePreserving_of_countable_partition {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {μ : Measure Ω} (A : I → Set Ω) (F : I → Ω → Ω) (f : Ω → Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hcover : ⋃ i, A i = univ) (hF : ∀ i, MeasurePreserving (F i) μ μ)
    (hinv : ∀ i, (F i) ⁻¹' A i = A i) (hf : ∀ i, EqOn f (F i) (A i)) :
    MeasurePreserving f μ μ := by
  have hpre (s : Set Ω) : f ⁻¹' s = ⋃ i, A i ∩ (F i) ⁻¹' s := by
    ext ω
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := mem_iUnion.mp (show ω ∈ ⋃ i, A i by rw [hcover]; trivial)
      refine mem_iUnion.mpr ⟨i, hi, ?_⟩
      change F i ω ∈ s
      rwa [← hf i hi]
    · intro hw
      obtain ⟨i, hi, hs⟩ := mem_iUnion.mp hw
      change f ω ∈ s
      rwa [hf i hi]
  have hm : Measurable f := fun s hs ↦ by
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦ (hA i).inter ((hF i).measurable hs)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, hpre, measure_iUnion]
  · have hc (i : I) : μ (A i ∩ F i ⁻¹' s) = μ (A i ∩ s) := by
      rw [show A i ∩ F i ⁻¹' s = F i ⁻¹' (A i ∩ s) by rw [preimage_inter, hinv],
        ← Measure.map_apply (hF i).measurable ((hA i).inter hs), (hF i).map_eq]
    simp_rw [hc]
    rw [← measure_iUnion, ← iUnion_inter, hcover, univ_inter]
    · exact fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left
    · exact fun i ↦ (hA i).inter hs
  · exact fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left
  · exact fun i ↦ (hA i).inter ((hF i).measurable hs)

/-- The first sample strictly above `a`, with the terminal index as the default. -/
noncomputable def firstGridAbove (a : ℝ) (g : ℕ → ℝ≥0) (N : ℕ) (p : C(ℝ≥0, ℝ)) : ℕ := by
  classical
  exact Nat.find (show ∃ k, k = N ∨ k < N ∧ a < p (g k) from ⟨N, Or.inl rfl⟩)

theorem firstGridAbove_eq_iff (a : ℝ) (g : ℕ → ℝ≥0) (N : ℕ) (p : C(ℝ≥0, ℝ)) (k : ℕ) :
    firstGridAbove a g N p = k ↔ (k = N ∨ k < N ∧ a < p (g k)) ∧ ∀ j < k, p (g j) ≤ a := by
  classical
  rw [firstGridAbove, Nat.find_eq_iff]
  refine and_congr_right ?_
  intro hk
  have hkN : k ≤ N := hk.elim le_of_eq fun h ↦ h.1.le
  constructor
  · intro h j hj
    exact le_of_not_gt fun ha ↦ h j hj (Or.inr ⟨hj.trans_le hkN, ha⟩)
  · intro h j hj hj'
    rcases hj' with rfl | ⟨_, ha⟩
    · exact (not_lt_of_ge hkN) hj
    · exact (not_lt_of_ge (h j hj)) ha

theorem firstGridAbove_le (a : ℝ) (g : ℕ → ℝ≥0) (N : ℕ) (p : C(ℝ≥0, ℝ)) :
    firstGridAbove a g N p ≤ N := by
  have h := (firstGridAbove_eq_iff a g N p _).mp rfl
  exact h.1.elim le_of_eq fun h ↦ h.1.le

private theorem measurableSet_firstGridAbove_eq (a : ℝ) (g : ℕ → ℝ≥0) (N k : ℕ) :
    MeasurableSet {p : C(ℝ≥0, ℝ) | firstGridAbove a g N p = k} := by
  have hEq : {p : C(ℝ≥0, ℝ) | firstGridAbove a g N p = k} =
      ({p | k = N} ∪ ({p | k < N} ∩ {p | a < p (g k)})) ∩
        ⋂ j : {j : ℕ // j < k}, {p | p (g j) ≤ a} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_iInter, Subtype.forall]
    exact firstGridAbove_eq_iff a g N p k
  rw [hEq]
  exact ((MeasurableSet.const _).union ((MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (ContinuousMap.measurable_eval (g k))))).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_le (ContinuousMap.measurable_eval (g j)) measurable_const)

private theorem reflectBrownianPath_eval_before {u t : ℝ≥0} (ht : t ≤ u) (p : C(ℝ≥0, ℝ)) :
    reflectBrownianPath u p t = p t := by
  change reflectAfter (fun r (f : C(ℝ≥0, ℝ)) ↦ f r) u t p = _
  rw [reflectAfter, ite_eq_left ht]

/-- Grid reflection preserves Brownian path law. The decision to reflect at a given
grid point depends only on the unchanged part of the path. -/
theorem measurePreserving_reflectFirstGridAbove (a : ℝ) {g : ℕ → ℝ≥0} (hg : Monotone g) (N : ℕ) :
    MeasurePreserving (fun p ↦ reflectBrownianPath (g (firstGridAbove a g N p)) p)
      brownianPathLaw brownianPathLaw := by
  let A (k : ℕ) := {p : C(ℝ≥0, ℝ) | firstGridAbove a g N p = k}
  let F (k : ℕ) := reflectBrownianPath (g k)
  apply measurePreserving_of_countable_partition A F
  · exact measurableSet_firstGridAbove_eq a g N
  · intro i j hij
    exact Set.disjoint_left.mpr fun p hi hj ↦ hij (hi.symm.trans hj)
  · apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨firstGridAbove a g N p, rfl⟩
  · exact fun k ↦ measurePreserving_reflectBrownianPath (g k)
  · intro k
    ext p
    change firstGridAbove a g N (F k p) = k ↔ firstGridAbove a g N p = k
    rw [firstGridAbove_eq_iff, firstGridAbove_eq_iff]
    have he (j : ℕ) (hj : j ≤ k) : F k p (g j) = p (g j) := reflectBrownianPath_eval_before (hg hj) p
    rw [he k le_rfl]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    constructor <;> intro h hj
    · simpa only [he j hj.le] using h hj
    · rw [he j hj.le]
      exact h hj
  · intro k p hp
    change firstGridAbove a g N p = k at hp
    simp only [hp, F]

end HalfSpaceKPZ
