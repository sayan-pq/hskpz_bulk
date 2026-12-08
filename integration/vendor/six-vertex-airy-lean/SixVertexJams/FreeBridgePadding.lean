import SixVertexJams.FreeBridgeEndpointPerturbation

namespace SixVertexJams.RowBridge

open Set Filter MeasureTheory LineEnsemble
open scoped Topology

noncomputable section

def padSite {B : ℕ} (k : ℕ) (x : Fin B) : Fin (B + 2 * k) :=
  ⟨x.val + k, by have := x.isLt; omega⟩

theorem padSite_injective {B : ℕ} (k : ℕ) : Function.Injective (@padSite B k) := by
  intro x y h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change x.val + k = y.val + k at hh
  omega

@[simp] theorem column_padSite {B : ℕ} (o : ℤ) (k : ℕ) (x : Fin B) :
    column (o - k) (padSite k x) = column o x := by
  unfold column padSite
  push_cast
  omega

def padFreeData {m n B : ℕ} (k : ℕ) (D : Data m n B) : Data m n (B + 2 * k) where
  start j := padSite k (D.start j)
  finish j := padSite k (D.finish j)
  lower := Wall.absent n
  upper := Wall.absent n

def padArray {m n B : ℕ} (k : ℕ) (x : Array m n B) : Array m n (B + 2 * k) :=
  fun p => padSite k (x p)

theorem padArray_injective {m n B : ℕ} (k : ℕ) : Function.Injective (@padArray m n B k) :=
  fun _ _ h => funext fun p => (padSite_injective k) (congrFun h p)

theorem weight_padArray {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (hLower : D.lower = Wall.absent n) (hUpper : D.upper = Wall.absent n)
    (k : ℕ) (x : Array m n B) :
    weight W (o - k) (padFreeData k D) (padArray k x) = weight W o D x := by
  unfold weight
  apply Finset.prod_congr rfl
  intro f _
  cases f <;> simp [factorWeight, padFreeData, padArray, hLower, hUpper, (padSite_injective k).eq_iff]

theorem exists_padArray_of_allowed {m n B : ℕ} (o : ℤ) (k : ℕ) (D : Data m n B)
    (y : Array m n (B + 2 * k)) (hy : Allowed (o - k) (padFreeData k D) y) :
    ∃ x : Array m n B, padArray k x = y := by
  have hBounds (j : Fin (m + 1)) (t : Fin (n + 1)) : k ≤ (y (j, t)).val ∧ (y (j, t)).val < B + k := by
    have hL := (monotone_allowed_row hy j) (Fin.zero_le t)
    have hR := (monotone_allowed_row hy j) (Fin.le_last t)
    dsimp only at hL hR
    rw [show y (j, 0) = padSite k (D.start j) from hy (.start j)] at hL
    rw [show y (j, Fin.last n) = padSite k (D.finish j) from hy (.finish j)] at hR
    change (D.start j).val + k ≤ (y (j, t)).val at hL
    change (y (j, t)).val ≤ (D.finish j).val + k at hR
    have h := (D.finish j).isLt
    exact ⟨by omega, by omega⟩
  let x : Array m n B := fun ⟨j, t⟩ => ⟨(y (j, t)).val - k, by obtain ⟨_, _⟩ := hBounds j t; omega⟩
  refine ⟨x, funext fun p => Fin.ext ?_⟩
  rcases p with ⟨j, t⟩
  change (y (j, t)).val - k + k = (y (j, t)).val
  exact Nat.sub_add_cancel (hBounds j t).1

theorem weight_padFreeData_eq_zero_of_not_range {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (k : ℕ) (y : Array m n (B + 2 * k)) (hy : y ∉ range (padArray k)) :
    weight W (o - k) (padFreeData k D) y = 0 := by
  by_contra h
  have hh := (weight_nonneg W (o - k) (padFreeData k D) y).lt_of_ne (Ne.symm h)
  exact hy (exists_padArray_of_allowed o k D y ((weight_pos_iff W _ _ _).mp hh))

theorem partition_padFreeData {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (hLower : D.lower = Wall.absent n) (hUpper : D.upper = Wall.absent n) (k : ℕ) :
    partition W (o - k) (padFreeData k D) = partition W o D := by
  classical
  unfold partition
  let S := Finset.univ.image (padArray (m := m) (n := n) (B := B) k)
  calc
    _ = ∑ y ∈ S, weight W (o - k) (padFreeData k D) y := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro y hy hOut
      exact weight_padFreeData_eq_zero_of_not_range W o D k y
        (fun h => hOut (Finset.mem_image.mpr (by obtain ⟨x, rfl⟩ := h; exact ⟨x, Finset.mem_univ _, rfl⟩)))
    _ = _ := by
      unfold S
      rw [Finset.sum_image (fun _ _ _ _ h => padArray_injective k h)]
      simp only [weight_padArray W o D hLower hUpper]

theorem probabilityMeasure_padFreeData {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (hLower : D.lower = Wall.absent n) (hUpper : D.upper = Wall.absent n) (k : ℕ)
    (hD : 0 < partition W o D) (hPad : 0 < partition W (o - k) (padFreeData k D)) :
    probabilityMeasure W (o - k) (padFreeData k D) hPad = (probabilityMeasure W o D hD).map (padArray k) := by
  apply Measure.ext_of_singleton
  intro y
  rw [probabilityMeasure_singleton, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases hy : y ∈ range (padArray (m := m) (n := n) (B := B) k)
  · obtain ⟨x, rfl⟩ := hy
    have he : (padArray k) ⁻¹' {padArray k x} = {x} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, (padArray_injective k).eq_iff]
    rw [he, probabilityMeasure_singleton]
    simp only [mass, weight_padArray W o D hLower hUpper, partition_padFreeData W o D hLower hUpper]
  · have he : (padArray k) ⁻¹' {y} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy ⟨x, hx⟩
    rw [he, measure_empty]
    simp only [mass, weight_padFreeData_eq_zero_of_not_range W o D k y hy, zero_div, ENNReal.ofReal_zero]

theorem rescaledBridgeLaw_padFreeData {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (hLower : D.lower = Wall.absent n) (hUpper : D.upper = Wall.absent n) (k : ℕ)
    (hD : 0 < partition W o D) (hPad : 0 < partition W (o - k) (padFreeData k D))
    (a v R : ℝ) :
    rescaledBridgeLaw W (o - k) (padFreeData k D) hPad a v R = rescaledBridgeLaw W o D hD a v R := by
  apply Subtype.ext
  change (probabilityMeasure W (o - k) (padFreeData k D) hPad).map (rescaledArray (o - k) a v R) =
    (probabilityMeasure W o D hD).map (rescaledArray o a v R)
  rw [probabilityMeasure_padFreeData W o D hLower hUpper k hD hPad,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext x j
  change rescaledColumnPath a v R (fun t => column (o - k) (padSite k (x (j, t)))) =
    rescaledColumnPath a v R (fun t => column o (x (j, t)))
  congr 1
  funext t
  exact column_padSite o k _

end

end SixVertexJams.RowBridge
