import SixVertexJams.GeometricLPPBoundaryFDD
import SixVertexJams.GeometricLPPExitMesh

/-!
# A canonical compact-window prefix of a geometric boundary
-/

namespace SixVertexJams.GeometricLPP

open Filter Set
open scoped Topology

noncomputable section

def geometricBoundaryPrefixSize (q S : ℝ) (n : ℕ) : ℕ :=
  min n (⌊S * geometricEdgeHorizontal q n⌋₊ + 1)

theorem geometricBoundaryPrefixSize_le (q S : ℝ) (n : ℕ) :
    geometricBoundaryPrefixSize q S n ≤ n := min_le_left _ _

theorem eventually_geometricBoundaryPrefixSize_eq {q S : ℝ} (hq : 0 < q) (h₁ : q < 1) (hS : 0 < S) :
    ∀ᶠ n in atTop, geometricBoundaryPrefixSize q S (n+1) =
      ⌊S * geometricEdgeHorizontal q (n+1)⌋₊ + 1 := by
  have h := (tendsto_geometricEdgeHorizontal_div_size q).const_mul S
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with n hn
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℝ) < n+1)] at hn
  apply min_eq_right
  apply Nat.succ_le_of_lt
  exact (Nat.floor_lt (mul_nonneg hS.le (geometricEdgeHorizontal_pos hq h₁ (Nat.succ_pos n)).le)).mpr
    (by simpa only [one_mul, Nat.cast_add, Nat.cast_one] using hn)

theorem tendsto_geometricBoundaryPrefixSize_succ {q S : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (hS : 0 < S) :
    Tendsto (fun n : ℕ => geometricBoundaryPrefixSize q S (n+1)) atTop atTop := by
  apply Tendsto.congr' (Filter.EventuallyEq.symm (eventually_geometricBoundaryPrefixSize_eq hq h₁ hS))
  have h := (tendsto_geometricEdgeHorizontal_succ hq h₁).const_mul_atTop hS
  exact tendsto_atTop_mono (fun _ => Nat.le_succ _) (tendsto_nat_floor_atTop.comp h)

theorem tendsto_geometricBoundaryPrefixRatio_succ {q S : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (hS : 0 < S) :
    Tendsto (fun n : ℕ => (geometricBoundaryPrefixSize q S (n+1) : ℝ) /
      geometricEdgeHorizontal q (n+1)) atTop (𝓝 S) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hH := tendsto_geometricEdgeHorizontal_succ hq h₁
  have hSmall : Tendsto (fun n : ℕ => 1/geometricEdgeHorizontal q (n+1)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hH
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hSmall
  filter_upwards [eventually_geometricBoundaryPrefixSize_eq hq h₁ hS] with n hn
  rw [hn, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs]
  let H := geometricEdgeHorizontal q (n+1)
  have hPos : 0 < H := geometricEdgeHorizontal_pos hq h₁ (Nat.succ_pos n)
  change |((⌊S*H⌋₊ : ℝ) + 1) / H - S| ≤ 1 / H
  rw [div_sub' hPos.ne', mul_comm H S, abs_div, abs_of_pos hPos,
    abs_of_nonneg (sub_nonneg.mpr (Nat.lt_floor_add_one (S*H)).le)]
  apply div_le_div_of_nonneg_right _ hPos.le
  linarith only [Nat.floor_le (mul_nonneg hS.le hPos.le)]

theorem tendsto_of_size_succ {X : Type*} {F : Filter X} {f : ℕ → X}
    (h : Tendsto (fun n => f (n+1)) atTop F) : Tendsto f atTop F := by
  have hp : Tendsto Nat.pred atTop atTop := tendsto_atTop_atTop.mpr fun n =>
    ⟨n+1, fun k hk => by rw [Nat.pred_eq_sub_one]; omega⟩
  apply (h.comp hp).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change f n.pred.succ = f n
  rw [Nat.succ_pred_eq_of_pos (by omega : 0 < n)]

theorem tendsto_boundaryObservationLaw_of_times {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (rL rR : ℝ)
    (a : ∀ n : ℕ, ι → AxisEntrance n n) {τ : ι → ℝ}
    (hTime : ∀ i, Tendsto (fun n => exitTime q n (a n i)) atTop (𝓝 (τ i))) :
    Tendsto (fun n => boundaryObservationLaw q hq h₁ rL rR (a n)) atTop
      (𝓝 (limitingBoundaryObservationLaw rL rR τ)) := by
  let T := 1 + ∑ i, |τ i|
  let S := T+1
  have hT : 0 < T := by dsimp [T]; positivity
  have hTS : T < S := by dsimp [S]; linarith
  have hS := hT.trans hTS
  refine tendsto_boundaryObservationLaw hq h₁ rL rR a hTime hT hTS (fun i => ?_)
    (geometricBoundaryPrefixSize q S) (geometricBoundaryPrefixSize_le q S) ?_ ?_
  · have h := Finset.single_le_sum (f := fun j => |τ j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have hb : |τ i| < T := by dsimp only [T]; linarith only [h]
    exact abs_lt.mp hb
  · exact tendsto_of_size_succ (f := geometricBoundaryPrefixSize q S)
      (tendsto_geometricBoundaryPrefixSize_succ hq h₁ hS)
  · exact tendsto_of_size_succ (f := fun n => (geometricBoundaryPrefixSize q S n : ℝ)/geometricEdgeHorizontal q n)
      (tendsto_geometricBoundaryPrefixRatio_succ hq h₁ hS)

end

end SixVertexJams.GeometricLPP
