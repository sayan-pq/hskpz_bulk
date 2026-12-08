import AggarwalHuang.BridgeEndpointSmoothing
import AggarwalHuang.CriticalNormalizedCut
import AggarwalHuang.SemicircleComparison
import AggarwalHuang.UnitBridgeGapComparison

/-!
# The finite-size upper comparison against Dyson motion

At each sampled right endpoint, padding the free bridge increases
every endpoint gap. The one-wall gap ordering and the quantitative
smoothing bound compare the original event to a Dyson gap tail.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem unitWallGapTail_le_dysonMotion {m k : ℕ} (hk : k ≤ m)
    (x y : Fin (m+1) → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) (f : UnitPath)
    (hP : 0 < independentUnitBridges x y (cutFloorEvent f))
    {d : ℝ} (hd : 0 < d) (hY : ∀ i, endpointGap y i ≤ criticalCount m/d)
    (u : UnitTime) (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1)
    {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (r : Fin k → ℝ) :
    normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
      (blockGapObservation b u hk ⁻¹' Ici r) ≤
    dysonMotionMeasure u ⟨x ∘ Fin.rev, fun _ _ h => hx.antitone (Fin.rev_le_rev.mpr h)⟩
      (dysonGapObservation a hk ⁻¹' Ici (fun j => (a/b)*r j-a*(2*e))) +
      ENNReal.ofReal (((m:ℝ)+1)*(u:ℝ)*((criticalCount m)^2/d)/e) := by
  let X : strictChamber (m+1) :=
    ⟨x ∘ Fin.rev,fun _ _ h => hx (Fin.rev_lt_rev.mpr h)⟩
  apply blockGapTail_le_dysonMotion_of_endpointCouplings hk X u hu hu' _ ha hb r
  intro Z
  let z := Z.val ∘ Fin.rev
  have hz : StrictAnti z := strictAnti_endpoint_reverse Z.prop
  let p := criticalCount m/d
  have hp : 0 < p := div_pos (criticalCount_pos m) hd
  let w := paddedRightEndpoint z p
  have hGap (i : Fin m) : endpointGap w i = endpointGap z i+p :=
    paddedRightEndpoint_gap z p i
  have hZ (i : Fin m) : 0 < endpointGap z i :=
    sub_pos.mpr (hz (Fin.castSucc_lt_succ (i := i)))
  have hw : StrictAnti w := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    apply sub_pos.mp
    change 0 < endpointGap w i
    rw [hGap]
    exact add_pos (hZ i) hp
  have hW (i : Fin m) : endpointGap y i ≤ endpointGap w i := by
    rw [hGap]
    exact (hY i).trans (le_add_of_nonneg_left (hZ i).le)
  have hxE : X.val ∘ Fin.rev = x := by funext i; simp [X]
  obtain ⟨ξ,hξ₁,hξ₂,hξO⟩ := exists_unitBridge_lowerWall_gapCoupling hx hy hx hw
    (fun _ => le_rfl) hW f hP
  have hLo : z ≤ w := by
    intro i
    have hRank : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hRank) hp.le)
  have hHi (i : Fin (m+1)) : w i ≤ z i+(criticalCount m)^2/d := by
    have hRank : (m:ℝ)-(i.val:ℝ) ≤ criticalCount m := by
      unfold criticalCount
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    change z i+((m:ℝ)-(i.val:ℝ))*p ≤ _
    apply add_le_add_right
    calc
      _ ≤ criticalCount m*p := mul_le_mul_of_nonneg_right hRank hp.le
      _ = _ := by dsimp only [p]; ring
  obtain ⟨ζ,hζ₁,hζ₂,hNear⟩ := exists_freeBrownianBlock_rightEndpoint_smoothing
    hx hz hw hLo hHi u he
  refine ⟨ξ,ζ,freeBrownianBlockLaw x w hx hw,hξ₁,hξ₂,hζ₁,?_,?_,hNear⟩
  · simpa only [hxE] using hζ₂
  · filter_upwards [hξO] with q hq j
    simpa only [blockGapObservation,one_mul] using
      hq (Fin.castLE hk j).castSucc (Fin.castLE hk j).succ
        (Fin.castSucc_lt_succ) u

end

end AggarwalHuang
