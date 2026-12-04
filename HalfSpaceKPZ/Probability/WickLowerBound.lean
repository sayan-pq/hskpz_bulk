module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convex lower bounds for finite positive Wick averages -/

noncomputable section

public section

open Set
open scoped InnerProductSpace

namespace HalfSpaceKPZ

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]

/-- The finite expression for a positive Wick average on a Euclidean noise space. -/
@[expose] def finiteWickPartition (m : J → ℝ) (f : J → E) (x : E) : ℝ :=
  ∑ j, m j * Real.exp (⟪f j,x⟫_ℝ - ‖f j‖^2/2)

/-- The test averaged under the finite Wick weights at one noise value. -/
@[expose] def wickPartitionMeanTest (m : J → ℝ) (f : J → E) (x : E) : E :=
  ∑ j, (m j * Real.exp (⟪f j,x⟫_ℝ - ‖f j‖^2/2) / finiteWickPartition m f x) • f j

theorem finiteWickPartition_pos (m : J → ℝ) (f : J → E) (x : E) (h₀ : ∀ j, 0 ≤ m j)
    (h₁ : ∃ j, 0 < m j) : 0 < finiteWickPartition m f x := by
  obtain ⟨j,hj⟩ := h₁
  exact (mul_pos hj (Real.exp_pos _)).trans_le
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (h₀ i) (Real.exp_nonneg _)) (Finset.mem_univ j))

/-- Jensen's inequality gives the exponential of a supporting affine
function as a deterministic lower bound for the partition function. -/
theorem finiteWickPartition_mul_exp_inner_meanTest_le (m : J → ℝ) (f : J → E) (x y : E)
    (h₀ : ∀ j, 0 ≤ m j) (h₁ : ∃ j, 0 < m j) :
    finiteWickPartition m f x * Real.exp ⟪wickPartitionMeanTest m f x, y-x⟫_ℝ ≤ finiteWickPartition m f y := by
  let A (j : J) := m j * Real.exp (⟪f j,x⟫_ℝ - ‖f j‖^2/2)
  let Z := finiteWickPartition m f x
  let w (j : J) := A j / Z
  have hZ : 0 < Z := finiteWickPartition_pos m f x h₀ h₁
  have hw (j : J) : 0 ≤ w j := div_nonneg (mul_nonneg (h₀ j) (Real.exp_nonneg _)) hZ.le
  have hw₁ : ∑ j, w j = 1 := by
    change ∑ j, A j / Z = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hJ := ConvexOn.map_sum_le convexOn_exp (t := Finset.univ) (w := w)
    (p := fun j ↦ ⟪f j,y-x⟫_ℝ) (fun i _ ↦ hw i) hw₁ (fun _ _ ↦ mem_univ _)
  have hI : ⟪wickPartitionMeanTest m f x, y-x⟫_ℝ = ∑ j, w j * ⟪f j,y-x⟫_ℝ := by
    simp only [wickPartitionMeanTest, sum_inner, real_inner_smul_left, w, A, Z]
  rw [hI]
  refine (mul_le_mul_of_nonneg_left hJ hZ.le).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change Z * (A j / Z * Real.exp ⟪f j,y-x⟫_ℝ) =
    m j * Real.exp (⟪f j,y⟫_ℝ - ‖f j‖^2/2)
  rw [← mul_assoc, mul_comm Z (A j / Z), div_mul_cancel₀ _ hZ.ne']
  change m j * Real.exp (⟪f j,x⟫_ℝ - ‖f j‖^2/2) * Real.exp ⟪f j,y-x⟫_ℝ = _
  rw [mul_assoc, ← Real.exp_add, inner_sub_right]
  congr 2
  ring

/-- A lower bound on the partition value and an upper bound on the norm of
the averaged test propagate to nearby noise values. -/
theorem finiteWickPartition_ge_exp_neg_dist (m : J → ℝ) (f : J → E) (x y : E)
    (h₀ : ∀ j, 0 ≤ m j) (h₁ : ∃ j, 0 < m j) {a L : ℝ}
    (ha : a ≤ finiteWickPartition m f x) (hL : ‖wickPartitionMeanTest m f x‖ ≤ L) :
    a * Real.exp (-L * dist y x) ≤ finiteWickPartition m f y := by
  have hInner : -L * dist y x ≤ ⟪wickPartitionMeanTest m f x,y-x⟫_ℝ := by
    rw [dist_eq_norm, neg_mul, neg_le]
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
  exact ((mul_le_mul ha (Real.exp_le_exp.mpr hInner) (Real.exp_nonneg _)
    (finiteWickPartition_pos m f x h₀ h₁).le)).trans (finiteWickPartition_mul_exp_inner_meanTest_le m f x y h₀ h₁)

/-- Values below an exponential threshold must be at least the corresponding
distance from the good set of noise values. -/
theorem le_infDist_of_finiteWickPartition_lt (m : J → ℝ) (f : J → E)
    (h₀ : ∀ j, 0 ≤ m j) (h₁ : ∃ j, 0 < m j) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (G : Set E) (hG : G.Nonempty)
    (hGood : ∀ x ∈ G, a ≤ finiteWickPartition m f x ∧ ‖wickPartitionMeanTest m f x‖ ≤ L)
    (y : E) {r : ℝ} (hy : finiteWickPartition m f y < a * Real.exp (-L*r)) :
    r ≤ Metric.infDist y G := by
  by_contra! h
  obtain ⟨x,hx,hxr⟩ := (Metric.infDist_lt_iff hG).mp h
  obtain ⟨hax,hLx⟩ := hGood x hx
  have hl := finiteWickPartition_ge_exp_neg_dist m f x y h₀ h₁ hax hLx
  have hr : -L*r ≤ -L*dist y x := mul_le_mul_of_nonpos_left hxr.le (neg_nonpos.mpr hL)
  exact (not_le_of_gt hy) ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) ha.le).trans hl)

end HalfSpaceKPZ
