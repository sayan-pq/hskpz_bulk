module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonSpatialCells
public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFirstChaos

/-! # The exact strip and ceiling-cell correspondence -/

noncomputable section

public section

open Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem oyPoissonSpatialGridRank_neg_eq_diffusiveRank (N : ℕ) (s z : ℝ) :
    oyPoissonSpatialGridRank N s (-z) = (N:ℤ)^2 - oyDiffusiveRank N z s := by
  unfold oyPoissonSpatialGridRank oyDiffusiveRank oyDiffusivePoint
  rw [show (N:ℝ)*s + √(N:ℝ)*(-z) =
    (((N:ℤ)^2:ℤ):ℝ) + (-((N:ℝ)^2 + √(N:ℝ)*z - (N:ℝ)*s)) by push_cast; ring,
    Int.ceil_intCast_add,Int.ceil_neg]
  simp only [sub_eq_add_neg]

/-- Reversing the descending strip index gives the ceiling of the positive
particle coordinate, with agreement at the half-open cell boundaries. -/
theorem mem_oyDiffusivePoint_oySpatialStrip_iff_gridRank {N l : ℕ} (hl : l ≤ N^2) (s z : ℝ) :
    (oyDiffusivePoint N (z,s)).1 ∈ oySpatialStrip (N^2-l) ↔
      oyPoissonSpatialGridRank N s (-z) = (l:ℤ) := by
  rw [oyPoissonSpatialGridRank_neg_eq_diffusiveRank]
  have hEq : (N:ℤ)^2-(l:ℤ) = ((N^2-l:ℕ):ℤ) := by
    rw [Int.natCast_sub hl,Nat.cast_pow]
  have he : (N:ℤ)^2-oyDiffusiveRank N z s = (l:ℤ) ↔
      oyDiffusiveRank N z s = (N:ℤ)^2-(l:ℤ) := by omega
  rw [he,hEq,oyDiffusiveRank,Int.floor_eq_iff,oySpatialStrip]
  push_cast
  rfl

end HalfSpaceKPZ.Polymer
