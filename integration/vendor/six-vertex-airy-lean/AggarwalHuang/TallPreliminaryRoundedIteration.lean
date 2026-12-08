import AggarwalHuang.TallPreliminaryRoundedStep
import AggarwalHuang.TopBridgeCouplingImprovement

/-!
# A genuine resampling improvement of the preliminary coupling

The step preserves the full bridge laws. Its failure budget increases
by twice the original ICE failure probability.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem eventually_tallPreliminary_resampling_improvement_rounded
    {B R α β : ℝ} (hB : 1 ≤ B) (hR : 4 ≤ R)
    (hβ : 3/8 ≤ β) (hα : 2*β-9/10 ≤ α) (hMax : α ≤ 9/10) :
    ∀ᶠ L' : ℝ in atTop,
      ∀ (k m N : ℕ), 0 < k → m+1 < N+1 → ((m+2:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ) →
      ∀ (L D S c : ℝ), 1 ≤ L → L' ≤ (k:ℝ)^D →
      L^(3*S*tallRectangleChi) ≤ L' → 1 ≤ S → 0 < c →
      ∀ {x y : Fin (N+1) → ℝ}, StrictAnti x → StrictAnti y →
      ∀ f g : UnitPath,
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) →
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)) →
      let μ := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      let ν := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
      let r := tallPreliminaryNextRank k L' (tallPreliminaryScaleExponent α β)
      ∀ π : ProbabilityMeasure (Block N × Block N),
      π.toMeasure.fst=μ → π.toMeasure.snd=ν →
      ∃ γ : ProbabilityMeasure (Block N × Block N),
        γ.toMeasure.fst=μ ∧ γ.toMeasure.snd=ν ∧
        γ.toMeasure (finiteBridgeNearOrder (N+1) r
          ((onScaleTime k^2/c)*(tallPreliminaryNextAspect k L' (tallPreliminaryScaleExponent α β))^(α-1/250)))ᶜ ≤
          π.toMeasure (finiteBridgeNearOrder (N+1) (m+2) ((onScaleTime k^2/c)*L'^α))ᶜ+
          2*μ (finiteBridgeInitialCouplingEvent k N (N+1) L D B β R S c)ᶜ := by
  filter_upwards [eventually_exists_tallUnitBridge_rounded_preliminary_step hB hR hβ hα hMax,
    eventually_tallPreliminaryNextRank_lt] with L' hLocal hRank
  intro k m N hk hTop hEq L D S c hL hLK hAspect hS hc x y hx hy f g hP hQ
  intro μ ν r π hπL hπR
  have hd := tallPreliminaryScaleExponent_bounds hα
  have hr : r ≤ m+1 := Nat.le_of_lt_succ
    (hRank k hk _ hd.1 hd.2 (m+2) hEq)
  refine exists_topBridge_resampling_improvement hTop hr L D B β R S c
    ((onScaleTime k^2/c)*L'^α)
    ((onScaleTime k^2/c)*(tallPreliminaryNextAspect k L' (tallPreliminaryScaleExponent α β))^(α-1/250))
    f g hP hQ ?_ π hπL hπR
  intro f' g' hP' hQ' hGap
  have hx' : StrictAnti (fun i => x (topBridgePick hTop i)) := fun _ _ h => hx h
  have hy' : StrictAnti (fun i => y (topBridgePick hTop i)) := fun _ _ h => hy h
  have hGap' (t : UnitTime) : f' t-L'^α*(onScaleTime k^2/c) ≤ g' t := by
    simpa only [mul_comm (L'^α)] using hGap t
  obtain ⟨_,ξ,hξL,hξR,hξ⟩ := hLocal k m hk hEq L D S c hL hLK hAspect hS hc
    hx' hy' f' g' hP' hQ' hGap'
  exact ⟨ξ,hξL,hξR,hξ⟩

end
end AggarwalHuang
