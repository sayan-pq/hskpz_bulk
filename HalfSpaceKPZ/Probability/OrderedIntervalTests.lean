module

public import HalfSpaceKPZ.Probability.OrderedWiener
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity

/-! # Elementary Wiener products on ordered intervals with arbitrary endpoints -/

noncomputable section

public section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace HalfSpaceKPZ

/-- One square-integrable test in each of a finite ordered list of open time
slabs. The intervals may have arbitrary real endpoints. -/
structure OrderedIntervalTests (n : ℕ) where
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  ordered : ∀ ⦃i j⦄, i < j → upper i ≤ lower j
  test : ∀ i, SupportedTests (Prod.snd ⁻¹' Ioo (lower i) (upper i))

namespace OrderedIntervalTests

variable {n : ℕ} (F G : OrderedIntervalTests n)

@[expose] def slab (i : Fin n) : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioo (F.lower i) (F.upper i)

theorem time_lt_of_mem_slab {i j : Fin n} (h : i < j) {z w : ℝ × ℝ}
    (hz : z ∈ F.slab i) (hw : w ∈ F.slab j) : z.2 < w.2 :=
  hz.2.trans ((F.ordered h).trans_lt hw.1)

theorem measurableSet_slab (i : Fin n) : MeasurableSet (F.slab i) :=
  measurable_snd measurableSet_Ioo

theorem pairwiseDisjoint_slab : Pairwise (fun i j ↦ Disjoint (F.slab i) (F.slab j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hz hw
  rcases lt_or_gt_of_ne hij with h | h
  · exact (lt_irrefl _) (F.time_lt_of_mem_slab h hz hw)
  · exact (lt_irrefl _) (F.time_lt_of_mem_slab h hw hz)

/-- The deterministic product of the tests on the ordered intervals. -/
@[expose] def tensor : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) :=
  slabTensor F.test

/-- The product of the independent noise coordinates. -/
@[expose] def integral : Lp ℝ 2 whiteNoiseLaw :=
  elementaryWienerL2 F.test F.pairwiseDisjoint_slab

theorem tensor_mem_orderedWienerTests : F.tensor ∈ OrderedWienerTests n := by
  have hsub : univ.pi F.slab ⊆ orderedSimplex n :=
    fun _ hz _ _ hij ↦ F.time_lt_of_mem_slab hij (hz _ (mem_univ _)) (hz _ (mem_univ _))
  apply (mem_supportedL2_iff volume).mpr
  exact ((mem_supportedL2_iff volume).mp
    (slabTensor_mem_supportedL2 F.measurableSet_slab F.test)).filter_mono
      (ae_mono (Measure.restrict_mono (compl_subset_compl.mpr hsub) le_rfl))

private def cellIndex (U : Finset ℝ) (u : ℝ) : ℕ :=
  (U.filter (fun r ↦ r ≤ u)).card

private theorem cellIndex_le (U : Finset ℝ) (u : ℝ) : cellIndex U u ≤ U.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem measurable_cellIndex (U : Finset ℝ) : Measurable (cellIndex U) := by
  have hEq (u : ℝ) : cellIndex U u = ∑ r ∈ U, if r ≤ u then (1 : ℕ) else 0 := by
    rw [cellIndex, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [funext hEq]
  exact U.measurable_fun_sum fun r _ ↦ Measurable.ite
    (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

private theorem cellIndex_lt {U : Finset ℝ} {c u v : ℝ} (hc : c ∈ U) (hu : u < c) (hv : c ≤ v) :
    cellIndex U u < cellIndex U v := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro r hr
    have h := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨h.1, h.2.trans (hu.le.trans hv)⟩
  · intro h
    have hc' : c ∈ U.filter (fun r ↦ r ≤ v) := Finset.mem_filter.mpr ⟨hc, hv⟩
    rw [← h] at hc'
    exact (not_le_of_gt hu) (Finset.mem_filter.mp hc').2

private def cell (U : Finset ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  {z | cellIndex U z.2 = j}

private theorem measurableSet_cell (U : Finset ℝ) (j : ℕ) : MeasurableSet (cell U j) :=
  ((measurable_cellIndex U).comp measurable_snd) (measurableSet_singleton j)

private theorem pairwiseDisjoint_cell (U : Finset ℝ) : Pairwise (fun i j ↦ Disjoint (cell U i) (cell U j)) :=
  fun _ _ h ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h (h₁.symm.trans h₂)

private def cellIndices (U : Finset ℝ) (i : Fin n) : Finset ℕ := by
  classical
  exact (Finset.range (U.card + 1)).filter fun k ↦ ∃ u ∈ Ioo (F.lower i) (F.upper i), cellIndex U u = k

private theorem slab_subset_iUnion_cellIndices (U : Finset ℝ) (i : Fin n) :
    F.slab i ⊆ ⋃ j ∈ F.cellIndices U i, cell U j := by
  classical
  intro z hz
  refine mem_iUnion₂.mpr ⟨cellIndex U z.2, ?_, rfl⟩
  unfold cellIndices
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (cellIndex_le U _)),
    z.2, hz, rfl⟩

private theorem strictMono_cellIndices (U : Finset ℝ) (hU : ∀ i, F.upper i ∈ U)
    (a : ∀ i, F.cellIndices U i) : StrictMono (fun i ↦ (a i).val) := by
  classical
  intro i j hij
  have hi := (a i).property
  have hj := (a j).property
  unfold cellIndices at hi hj
  obtain ⟨u, hu, he⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨v, hv, hf⟩ := (Finset.mem_filter.mp hj).2
  change (a i).val < (a j).val
  rw [← he, ← hf]
  exact cellIndex_lt (hU i) hu.2 ((F.ordered hij).trans hv.1.le)

private def cut (U : Finset ℝ) (i : Fin n) (j : F.cellIndices U i) : SupportedTests (cell U j) :=
  cutSlabTest _ (measurableSet_cell U j) (F.test i).val

private theorem sum_cut (U : Finset ℝ) (i : Fin n) :
    (∑ j : F.cellIndices U i, (F.cut U i j).val) = (F.test i).val :=
  sum_cutSlabTest (F.test i) (F.cellIndices U i) (measurableSet_cell U)
    (pairwiseDisjoint_cell U) (F.slab_subset_iUnion_cellIndices U i)

private theorem tensor_refinement (U : Finset ℝ) :
    F.tensor = ∑ a : ∀ i, F.cellIndices U i, slabTensor (fun i ↦ F.cut U i (a i)) :=
  slabTensor_sum_refinement _ _ _ (F.sum_cut U)

private theorem integral_refinement (U : Finset ℝ) (hU : ∀ i, F.upper i ∈ U) :
    F.integral = ∑ a : ∀ i, F.cellIndices U i, elementaryWienerL2 (fun i ↦ F.cut U i (a i))
      ((pairwiseDisjoint_cell U).comp_of_injective (F.strictMono_cellIndices U hU a).injective) :=
  elementaryWienerL2_sum_refinement _ _ _ (F.sum_cut U) F.pairwiseDisjoint_slab _

/-- A common partition at the right endpoints gives the Gram identity for
two arbitrary ordered interval products. -/
theorem gram : ⟪F.tensor, G.tensor⟫_ℝ = ⟪F.integral, G.integral⟫_ℝ := by
  classical
  let U := Finset.univ.image F.upper ∪ Finset.univ.image G.upper
  have hF (i : Fin n) : F.upper i ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hG (i : Fin n) : G.upper i ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [F.tensor_refinement U, G.tensor_refinement U,
    F.integral_refinement U hF, G.integral_refinement U hG]
  simp only [sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
    gridWiener_gram (F.strictMono_cellIndices U hF a) (G.strictMono_cellIndices U hG b) _ _
      (pairwiseDisjoint_cell U)

end OrderedIntervalTests

/-- Regard a bounded dyadic product as a product on its open time intervals.
Removing the lower endpoint of each time interval changes a null set. -/
@[expose] def OrderedSlabProduct.toIntervalTests {n : ℕ} (F : OrderedSlabProduct n) :
    OrderedIntervalTests n where
  lower i := (F.1.2.2.val i : ℝ) / 2 ^ F.1.1
  upper i := ((F.1.2.2.val i : ℝ) + 1) / 2 ^ F.1.1
  ordered _ _ hij :=
    div_le_div_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr (F.1.2.2.property hij))
      (by positivity)
  test i := by
    refine ⟨(F.2 i).val, ?_⟩
    have hnull := (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae
      ((volume : Measure ℝ).ae_ne ((F.1.2.2.val i : ℝ) / 2 ^ F.1.1))
    filter_upwards [(F.2 i).property, hnull] with z hz hn h
    refine hz fun hs ↦ h ?_
    have ht : z.2 ∈ Ico ((F.1.2.2.val i : ℝ) / 2 ^ F.1.1)
        (((F.1.2.2.val i : ℝ) + 1) / 2 ^ F.1.1) := hs.2
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hn), ht.2⟩

@[simp] theorem OrderedSlabProduct.toIntervalTests_tensor {n : ℕ} (F : OrderedSlabProduct n) :
    F.toIntervalTests.tensor = F.tensor := by
  apply Lp.ext
  filter_upwards [coeFn_slabTensor F.toIntervalTests.test, coeFn_slabTensor F.2] with z hF hG
  exact hF.trans hG.symm

@[simp] theorem OrderedSlabProduct.toIntervalTests_integral {n : ℕ} (F : OrderedSlabProduct n) :
    F.toIntervalTests.integral = F.integral := by
  apply Lp.ext
  filter_upwards [coeFn_elementaryWienerL2 F.toIntervalTests.test
    F.toIntervalTests.pairwiseDisjoint_slab,
    coeFn_elementaryWienerL2 F.2 F.1.pairwiseDisjoint_slabs] with ω hF hG
  exact hF.trans hG.symm

/-- Multiple integration agrees with the white-noise product on every
strictly time-ordered list of open intervals. -/
theorem orderedWienerIntegral_intervalTensor {n : ℕ} (F : OrderedIntervalTests n) :
    orderedWienerIntegral n ⟨F.tensor, F.tensor_mem_orderedWienerTests⟩ = F.integral := by
  let f : OrderedWienerTests n := ⟨F.tensor, F.tensor_mem_orderedWienerTests⟩
  let I := orderedWienerIntegral n
  have hinner : (innerSL ℝ F.integral).comp I.toContinuousLinearMap = innerSL ℝ f := by
    apply orderedWienerTests_continuousLinearMap_ext
    intro G
    change ⟪F.integral, I ⟨G.tensor, G.tensor_mem_orderedWienerTests⟩⟫_ℝ = ⟪F.tensor, G.tensor⟫_ℝ
    rw [show I ⟨G.tensor, G.tensor_mem_orderedWienerTests⟩ = G.integral
      from orderedWienerIntegral_tensor G]
    simpa using (F.gram G.toIntervalTests).symm
  have hIF : ⟪F.integral, I f⟫_ℝ = ⟪f, f⟫_ℝ := DFunLike.congr_fun hinner f
  have hFI : ⟪I f, F.integral⟫_ℝ = ⟪f, f⟫_ℝ := (real_inner_comm F.integral (I f)).trans hIF
  have hFF : ⟪F.integral, F.integral⟫_ℝ = ⟪f, f⟫_ℝ := (F.gram F).symm
  have hII := I.inner_map_map f f
  have hh : ⟪I f - F.integral, I f - F.integral⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hIF, hFI, hFF, hII]
    simp only [sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

end HalfSpaceKPZ
