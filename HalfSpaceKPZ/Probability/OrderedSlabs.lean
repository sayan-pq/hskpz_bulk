module

public import HalfSpaceKPZ.Probability.SlabDensity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Density of elementary products on the time-ordered simplex -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace HalfSpaceKPZ

/-- The open time-order condition on an (n)-tuple of space-time points. -/
@[expose] def orderedSimplex (n : ℕ) : Set (Fin n → ℝ × ℝ) :=
  {z | StrictMono fun i ↦ (z i).2}

theorem measurableSet_orderedSimplex (n : ℕ) : MeasurableSet (orderedSimplex n) := by
  have heq : orderedSimplex n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
      {z : Fin n → ℝ × ℝ | (z i).2 < (z j).2} := by
    ext z
    simp only [orderedSimplex, mem_ofPred_eq, mem_iInter, StrictMono]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_snd.comp (measurable_pi_apply i))
      (measurable_snd.comp (measurable_pi_apply j))

/-- The grid cell with dyadic time index (k) and spatial cutoff (M). -/
@[expose] noncomputable def dyadicSlab (m M : ℕ) (k : ℤ) : Set (ℝ × ℝ) :=
  Icc (-(M : ℝ)) M ×ˢ Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)

theorem measurableSet_dyadicSlab (m M : ℕ) (k : ℤ) :
    MeasurableSet (dyadicSlab m M k) :=
  measurableSet_Icc.prod measurableSet_Ico

theorem volume_dyadicSlab_ne_top (m M : ℕ) (k : ℤ) :
    (volume : Measure (ℝ × ℝ)) (dyadicSlab m M k) ≠ ∞ := by
  change (volume : Measure ℝ).prod volume (Icc (-(M : ℝ)) M ×ˢ
    Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)) ≠ ∞
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Ico]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem time_lt_of_mem_dyadicSlab {m M M' : ℕ} {i j : ℤ} (hij : i < j)
    {z w : ℝ × ℝ} (hz : z ∈ dyadicSlab m M i) (hw : w ∈ dyadicSlab m M' j) :
    z.2 < w.2 := by
  have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hij
  exact hz.2.2.trans_le ((div_le_div_of_nonneg_right h (by positivity)).trans hw.2.1)

theorem pairwiseDisjoint_dyadicSlab (m M : ℕ) :
    Pairwise (fun i j : ℤ ↦ Disjoint (dyadicSlab m M i) (dyadicSlab m M j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (lt_irrefl z.2) (time_lt_of_mem_dyadicSlab h hi hj)
  · exact (lt_irrefl z.2) (time_lt_of_mem_dyadicSlab h hj hi)

/-- A countable family of bounded boxes inside the ordered simplex. -/
abbrev OrderedSlabBox (n : ℕ) := ℕ × ℕ × {k : Fin n → ℤ // StrictMono k}

@[expose] noncomputable def OrderedSlabBox.slabs {n : ℕ} (B : OrderedSlabBox n)
    (i : Fin n) : Set (ℝ × ℝ) :=
  dyadicSlab B.1 B.2.1 (B.2.2.val i)

theorem OrderedSlabBox.measurableSet_slabs {n : ℕ} (B : OrderedSlabBox n) (i : Fin n) :
    MeasurableSet (B.slabs i) :=
  measurableSet_dyadicSlab _ _ _

theorem OrderedSlabBox.volume_slabs_ne_top {n : ℕ} (B : OrderedSlabBox n) (i : Fin n) :
    (volume : Measure (ℝ × ℝ)) (B.slabs i) ≠ ∞ :=
  volume_dyadicSlab_ne_top _ _ _

theorem OrderedSlabBox.pairwiseDisjoint_slabs {n : ℕ} (B : OrderedSlabBox n) :
    Pairwise (fun i j ↦ Disjoint (B.slabs i) (B.slabs j)) :=
  fun _ _ h ↦ pairwiseDisjoint_dyadicSlab _ _ (fun hh ↦ h (B.2.2.property.injective hh))

theorem OrderedSlabBox.pi_subset {n : ℕ} (B : OrderedSlabBox n) :
    univ.pi B.slabs ⊆ orderedSimplex n :=
  fun _ hz _ _ hij ↦ time_lt_of_mem_dyadicSlab (B.2.2.property hij)
    (hz _ (mem_univ _)) (hz _ (mem_univ _))

/-- Every strictly time-ordered tuple lies in a single bounded dyadic slab box. -/
theorem iUnion_orderedSlabBox (n : ℕ) : (⋃ B : OrderedSlabBox n, univ.pi B.slabs) =
    orderedSimplex n := by
  refine subset_antisymm (iUnion_subset fun B ↦ B.pi_subset) ?_
  intro z hz
  have hmono : StrictMono (fun i : Fin n ↦ (z i).2) := hz
  let k (m : ℕ) (i : Fin n) : ℤ := ⌊(2 : ℝ) ^ m * (z i).2⌋
  have hm : ∀ᶠ m : ℕ in atTop, StrictMono (k m) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases h : i < j
    · have hgap : 0 < (z j).2 - (z i).2 := sub_pos.mpr (hmono h)
      have hgrow := tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1 : ℝ) < 2)) (1 / ((z j).2 - (z i).2))
      filter_upwards [hgrow] with m hm _
      have hle := (div_le_iff₀ hgap).mp hm
      by_contra! hfloor
      have hc : ((k m j : ℤ) : ℝ) ≤ (k m i : ℝ) := by exact_mod_cast hfloor
      have hnext : (2 : ℝ) ^ m * (z j).2 < (k m j : ℝ) + 1 := Int.lt_floor_add_one _
      have hki : (k m i : ℝ) ≤ (2 : ℝ) ^ m * (z i).2 := Int.floor_le _
      linarith [mul_sub ((2 : ℝ) ^ m) (z j).2 (z i).2]
    · exact Eventually.of_forall fun _ hij ↦ False.elim (h hij)
  obtain ⟨m, hm⟩ := hm.exists
  have hM : ∀ᶠ M : ℕ in atTop, ∀ i : Fin n, |(z i).1| ≤ (M : ℝ) :=
    eventually_all.mpr fun i ↦ tendsto_atTop.1 tendsto_natCast_atTop_atTop |(z i).1|
  obtain ⟨M, hM⟩ := hM.exists
  refine mem_iUnion.mpr ⟨⟨m, M, k m, hm⟩, fun i _ ↦ ⟨abs_le.mp (hM i), ?_⟩⟩
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  · rw [mul_comm]
    exact Int.floor_le _
  · rw [mul_comm]
    exact Int.lt_floor_add_one _

/-- The linear span of the elementary products from all ordered dyadic boxes. -/
@[expose] noncomputable def orderedSlabTensorSpan (n : ℕ) : Submodule ℝ
    (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) :=
  ⨆ B : OrderedSlabBox n, slabTensorSpan B.slabs

/-- Ordered elementary products are dense among (L²) functions supported on the simplex. -/
theorem orderedSlabTensorSpan_topologicalClosure (n : ℕ) :
    (orderedSlabTensorSpan n).topologicalClosure = supportedL2 volume (orderedSimplex n) := by
  apply closure_eq_supportedL2_of_orthogonal volume
  · refine iSup_le fun B ↦ ?_
    refine (slabTensorSpan B.slabs).le_topologicalClosure.trans ?_
    rw [slabTensorSpan_topologicalClosure B.measurableSet_slabs B.volume_slabs_ne_top]
    intro F hF
    exact (mem_supportedL2_iff volume).mpr
      (((mem_supportedL2_iff volume).mp hF).filter_mono
        (ae_mono (Measure.restrict_mono (compl_subset_compl.mpr B.pi_subset) le_rfl)))
  · intro F hF
    rw [← iUnion_orderedSlabBox]
    refine (ae_restrict_iUnion_iff _ _).mpr fun B ↦ ?_
    exact ae_eq_zero_restrict_box_of_mem_orthogonal_slabTensorSpan
      B.measurableSet_slabs B.volume_slabs_ne_top
      (Submodule.orthogonal_le (le_iSup (fun C : OrderedSlabBox n ↦ slabTensorSpan C.slabs) B) hF)

end HalfSpaceKPZ
