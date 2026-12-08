import AggarwalHuang.BridgeGapComparison
import AggarwalHuang.CriticalNormalizedCut
import AggarwalHuang.UnitBridgeHeightSmoothing

/-!
# The finite bridge comparison for the critical lower gap bound
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal BigOperators

noncomputable section

/-- A nearby lower smooth wall can be used for the convex-wall gap
comparison. The error depends on the observed ranks only. -/
theorem referenceGapTail_le_unitWallGapTail {m k : ℕ} (hk : k ≤ m)
    {x y x' y' : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x' i ≤ endpointGap x i)
    (hY : ∀ i, endpointGap y' i ≤ endpointGap y i)
    (f h g : UnitPath) {d : ℝ} (hd : 0 ≤ d)
    (hNear : ∀ t, h t ≤ f t ∧ f t ≤ h t+d)
    (hClear₀ : x' (Fin.last m)-g unitTimeZero ≤ x (Fin.last m)-h unitTimeZero)
    (hClear₁ : y' (Fin.last m)-g unitTimeOne ≤ y (Fin.last m)-h unitTimeOne)
    (hConv : ∀ a b t : UnitTime, (t : ℝ) = ((a:ℝ)+(b:ℝ))/2 →
      h t-g t ≤ ((h a-g a)+(h b-g b))/2)
    (hP : 0 < independentUnitBridges x y (cutFloorEvent f))
    (hQ : 0 < independentUnitBridges x' y' (cutFloorEvent g))
    (u : UnitTime) {scale e : ℝ} (hScale : 0 < scale) (he : 0 < e) (r : Fin k → ℝ) :
    normalizedRestriction (independentUnitBridges x' y') (cutFloorEvent g)
      (blockGapObservation scale u hk ⁻¹' Ici (fun j => r j+2*scale*e)) ≤
    normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
      (blockGapObservation scale u hk ⁻¹' Ici r) + ENNReal.ofReal (((k:ℝ)+1)*d/e) := by
  have hHpos : 0 < independentUnitBridges x y (cutFloorEvent h) := by
    apply hP.trans_le
    apply measure_mono
    intro p hp t
    exact ⟨(hp t).1,fun i => ⟨(EReal.coe_le_coe_iff.mpr (hNear t).1).trans_lt ((hp t).2 i).1,
      ((hp t).2 i).2⟩⟩
  obtain ⟨ζ,hζ₁,hζ₂,hζ⟩ := exists_unitBridge_gapCoupling_of_convexWallDifference
    hx' hy' hx hy hX hY g h hQ hHpos hClear₀ hClear₁ hConv
  let S (j : Fin (k+1)) : Fin (m+1) × UnitTime := (Fin.castLE (Nat.succ_le_succ hk) j,u)
  have hConst (v : UnitTime) : unitChord d d v = d := by
    rw [unitChord_apply]
    ring
  obtain ⟨ξ,hξ₁,hξ₂,_,hξNear⟩ := exists_unitBridgeHeightCoupling_finiteSite_smoothing
    hx hy hx hy le_rfl le_rfl h f (fun t => (hNear t).1)
    (c := d) (d := d) (fun i => le_add_of_nonneg_right hd)
    (fun i => le_add_of_nonneg_right hd)
    (fun t => by rw [hConst]; exact (hNear t).2) hHpos hP S he
  refine lower_blockGapTail_le_of_smoothing_with_error hk hξ₂ hξ₁ hζ₁ hζ₂ u hScale ?_ ?_ r
  · simp only [S,hConst,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hξNear
    simpa only [abs_sub_comm] using hξNear
  · filter_upwards [hζ] with p hp j
    simpa only [blockGapObservation,one_mul] using
      hp.1 (Fin.castLE hk j).castSucc (Fin.castLE hk j).succ (Fin.castSucc_lt_succ) u

end

end AggarwalHuang
