import SixVertexJams.GeometricCriticalExterior
import SixVertexJams.GeometricRoundedMeshSampling

/-!
# Geometric exit maxima and their compact truncations
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

local instance (j : ℕ) : Nonempty (RoundedMeshLabel j) :=
  ⟨Sum.inr ⟨0, roundedMeshCount_pos j⟩⟩

def squareExitMaximum (q : ℝ) {n : ℕ} (x : Rectangle (n+1) (n+1)) : ℝ :=
  (Finset.univ : Finset (AxisEntrance n n)).sup' Finset.univ_nonempty (centeredExitScore q x)

def windowExitSet (q T : ℝ) (n : ℕ) : Finset (AxisEntrance n n) :=
  Finset.univ.filter (fun a => |exitTime q n a| ≤ T)

theorem mem_windowExitSet (q T : ℝ) (n : ℕ) (a : AxisEntrance n n) :
    a ∈ windowExitSet q T n ↔ |exitTime q n a| ≤ T := by simp [windowExitSet]

def compactExitMaximum (q T : ℝ) {n : ℕ} (x : Rectangle (n+1) (n+1)) : ℝ :=
  if ht : (windowExitSet q T n).Nonempty then
    (windowExitSet q T n).sup' ht (centeredExitScore q x)
  else centeredExitScore q x (.inr 0)

def compactExitMaximumLaw (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (r T : ℝ) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  (criticalRectangleLaw q hq h₁ (-r) 0 n).map (measurable_of_countable (compactExitMaximum q T)).aemeasurable

theorem eventually_windowExitSet_nonempty {q T : ℝ} (hq : 0 < q) (h₁ : q < 1) (hT : 0 < T) :
    ∀ᶠ n in atTop, (windowExitSet q T n).Nonempty := by
  have h := ((continuous_abs.tendsto 0).comp (tendsto_exitTime_meshExitAt hq h₁ 0))
  rw [abs_zero] at h
  filter_upwards [h.eventually_lt_const hT] with n hn
  exact ⟨meshExitAt q n 0, (mem_windowExitSet _ _ _ _).mpr hn.le⟩

theorem compactExitMaximum_le_square (q T : ℝ) {n : ℕ} (x : Rectangle (n+1) (n+1)) :
    compactExitMaximum q T x ≤ squareExitMaximum q x := by
  unfold compactExitMaximum squareExitMaximum
  split_ifs with h
  · exact (Finset.sup'_le_iff _ _).mpr fun a _ => Finset.le_sup' _ (Finset.mem_univ a)
  · exact Finset.le_sup' _ (Finset.mem_univ (Sum.inr 0 : AxisEntrance n n))

theorem criticalDiagonalHeightLaw_succ_eq_exitMaximumLaw
    (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (rL rR : ℝ) (n : ℕ) :
    (criticalDiagonalHeightLaw q hq h₁ rL rR (n+1) : Measure ℝ) =
      (criticalRectangleLaw q hq h₁ rL rR n : Measure (Rectangle (n+1) (n+1))).map
        (squareExitMaximum q) := by
  let p := criticalBoundaryParameter q rL (n+1)
  let v := criticalBoundaryParameter q rR (n+1)
  let μ := rectangleLaw (n+1) (n+1) p v (diagonalBulkParameter q)
  let F := reflectBulkOnly (n+1) (n+1)
  change μ.map (centeredDiagonalHeight q (n+1) ∘ lastPassage (n+1) (n+1)) = μ.map _
  have hF : μ.map F = μ := rectangleLaw_map_reflectBulkOnly _ _ _ _ _
  nth_rw 2 [← hF]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable F)]
  congr 1
  funext x
  rw [show (squareExitMaximum q ∘ F) x = scaledRectangleHeight q x from
    (scaledRectangleHeight_eq_exitMaximum hq h₁ x).symm]
  change centeredDiagonalHeight q (n+1) (lastPassage (n+1) (n+1) x) = _
  unfold centeredDiagonalHeight diagonalReciprocalScale scaledRectangleHeight geometricEdgeVertical
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  simp only [div_eq_mul_inv, mul_inv, Nat.cast_add, Nat.cast_one]
  ring

theorem eventually_roundedLowerMesh_le_compact {q T : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (hT : 0 < T) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ (x : Rectangle (n+1) (n+1)),
      (Finset.univ.sup' Finset.univ_nonempty (fun i : RoundedMeshLabel j =>
        centeredExitScore q x (roundedMeshOldTarget q T j n i))) ≤ compactExitMaximum q T x := by
  have hTime : ∀ᶠ n in atTop, ∀ i : RoundedMeshLabel j,
      exitTime q n (roundedMeshOldTarget q T j n i) ∈ Ioo (-T) T := by
    apply eventually_all.mpr
    intro i
    have ht := roundedMeshLimitTime_mem_open hT j i
    exact (tendsto_roundedMeshOldTarget_time hq h₁ hT j i).eventually (Ioo_mem_nhds ht.1 ht.2)
  filter_upwards [hTime, eventually_windowExitSet_nonempty hq h₁ hT] with n h hn x
  rw [compactExitMaximum, dif_pos hn]
  apply (Finset.sup'_le_iff _ _).mpr
  intro i _
  exact Finset.le_sup' _ ((mem_windowExitSet ..).mpr (abs_lt.mpr (h i)).le)

theorem compactExitMaximum_Ioi {n : ℕ} (q T z : ℝ) (hn : (windowExitSet q T n).Nonempty) :
    (compactExitMaximum q T : Rectangle (n+1) (n+1) → ℝ) ⁻¹' Ioi z =
      {x | ∃ a : AxisEntrance n n, |exitTime q n a| ≤ T ∧ z < centeredExitScore q x a} := by
  ext x
  change z < compactExitMaximum q T x ↔ _
  rw [compactExitMaximum, dif_pos hn, Finset.lt_sup'_iff]
  simp only [mem_windowExitSet, mem_setOf_eq]

theorem squareExitMaximum_Ioi_subset {n : ℕ} (q T z : ℝ) (hn : (windowExitSet q T n).Nonempty) :
    (squareExitMaximum q : Rectangle (n+1) (n+1) → ℝ) ⁻¹' Ioi z ⊆
      (compactExitMaximum q T ⁻¹' Ioi z) ∪ criticalExteriorExitEvent q n T z := by
  intro x hx
  change z < squareExitMaximum q x at hx
  unfold squareExitMaximum at hx
  obtain ⟨a,_,ha⟩ := (Finset.lt_sup'_iff _).mp hx
  rw [compactExitMaximum_Ioi q T z hn]
  by_cases h : |exitTime q n a| ≤ T
  · exact Or.inl ⟨a,h,ha⟩
  · exact Or.inr ⟨a,(lt_of_not_ge h).le,ha⟩

end

end SixVertexJams.GeometricLPP
