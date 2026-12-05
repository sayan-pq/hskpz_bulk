module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeBrownianPathLimit

/-! # Reading the actual path limit on microscopic floor grids -/

noncomputable section
public section

open Filter MeasureTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The last completed microscopic word bin when the physical time is `t`. -/
@[expose] def rankThreeFloorEdge (N : ℕ) (t : ℝ) : ℝ :=
  rankThreeMicroEdge N (⌊(N:ℝ)*t⌋ : ℤ).toNat

/-- The error from centering by the physical time instead of the last
completed microscopic bin is at most a single scaled step. -/
theorem rankThreeFloorTimeCentering_error (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(Real.sqrt (N:ℝ))⁻¹ * ((N:ℝ)*t - ((⌊(N:ℝ)*t⌋ : ℤ).toNat:ℝ))| ≤ (Real.sqrt (N:ℝ))⁻¹ := by
  have he : ((⌊(N:ℝ)*t⌋ : ℤ).toNat:ℝ) = (⌊(N:ℝ)*t⌋:ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) ht))
  have hC : 0 ≤ (Real.sqrt (N:ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [he,abs_mul,abs_of_nonneg hC,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact mul_le_of_le_one_right hC (by linarith [Int.lt_floor_add_one ((N:ℝ)*t)])

/-- At the bin edges the readout of the continuum-scaled chronological
path is the equally scaled exact integral GT insertion state. -/
theorem tropicalRankThreePackedPath_chronological_floorEdge {N m : ℕ} (hN : 0 < N)
    (ω : ℕ → RankThreeWord) (x : RankThreeIntegralArray) (hx : x.Interlaces)
    (d t : ℝ) (hk : (⌊(N:ℝ)*t⌋ : ℤ).toNat ≤ m) :
    tropicalRankThreePackedPath
      ((tropicalRankThreeAffineState (Real.sqrt (N:ℝ))⁻¹ d x.toTropicalState).coordinates,
        rankThreeCenteredChronologicalDriver N m ω) (rankThreeFloorEdge N t) =
      (tropicalRankThreeAffineState (Real.sqrt (N:ℝ))⁻¹
        (d-(Real.sqrt (N:ℝ))⁻¹*((⌊(N:ℝ)*t⌋ : ℤ).toNat:ℝ))
        (rankThreeInsertWord x (rankThreeChronologicalLetters ω (⌊(N:ℝ)*t⌋ : ℤ).toNat)).toTropicalState).coordinates :=
  tropicalRankThreePackedPath_chronological_edge hN ω x hx d ⟨(⌊(N:ℝ)*t⌋ : ℤ).toNat,Nat.lt_succ_of_le hk⟩

end HalfSpaceKPZ.Polymer
