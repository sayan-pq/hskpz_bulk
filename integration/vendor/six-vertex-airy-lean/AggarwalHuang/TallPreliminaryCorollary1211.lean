import AggarwalHuang.TallPreliminaryUniformCorollary1210
import AggarwalHuang.BridgeQuantileCoupling

/-!
# The quantile comparison in Corollary 12.11

The free bottom curve provides a random lower wall for the retained
top ranks. The completed conditional ICE event integrates back to the
original full ICE event.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem exists_tallUnitBridge_quantile_comparison_uniform_cutoff
    {B R : ℝ} (hB : 1 ≤ B) (hR : 4 ≤ R) :
    ∃ C > 0, ∃ M₀ : ℕ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ β : ℝ, 3/8 ≤ β → β ≤ 7/8 →
      ∃ ζ ∈ Icc ((2:ℝ)^(-(250:ℤ))) (19/20),
      ∀ L' : ℝ, C₀ ≤ L' →
      ∀ (k N : ℕ), 0 < k → M₀ ≤ N →
      ((N+1:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ) →
      ∀ (L D S : ℝ), 1 ≤ L → 0 ≤ D → L' ≤ (k:ℝ)^D →
      L^(4*S*tallRectangleChi/ζ) ≤ L' → 1 ≤ S →
      ∀ {x y : Fin (N+1) → ℝ}, StrictAnti x → StrictAnti y →
      ∀ f : UnitPath,
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) →
      let μ := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      ∀ (t : UnitTime) (γ : ℤ → EReal) (m : ℕ → ℕ),
      μ (finiteBridgeQuantileEvent N ⌈(L'^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊ t
        (tallBridgeUnitScale k/onScaleTime k^2) γ m ((L'^ζ)^(2*β-7/8)))ᶜ ≤
          ((3:ℝ≥0∞)^(250:ℕ)+1)*
            μ (tallUnitInitialCouplingEvent k N L D B β R S (tallBridgeUnitScale k))ᶜ+
            ENNReal.ofReal (C*Real.exp (-(1/5)*((N+1:ℕ):ℝ)))+
            2*freeOrderedBridgeMeasure x y (finiteBridgeQuantileEvent N
              ⌈(L'^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊ t (tallBridgeUnitScale k/onScaleTime k^2) γ m 0)ᶜ := by
  obtain ⟨C,hC,M₀,C₀,hC₀,hCor⟩ := exists_tallUnitBridge_free_comparison_uniform_cutoff_with_exponent_bound hB hR
  refine ⟨C,hC,M₀,C₀,hC₀,?_⟩
  intro β hβ hβ'
  obtain ⟨ζ,hζ,hCor⟩ := hCor β hβ hβ'
  refine ⟨ζ,hζ,?_⟩
  intro L' hLarge k N hk hN hCount L D S hL hD hLK hAspect hS x y hx hy f hP μ t γ m
  obtain ⟨π,hπL,hπR,hπ⟩ := hCor L' hLarge k N hk hN hCount L D S hL hD hLK hAspect hS hx hy f hP
  obtain ⟨ρ,hρL,hρR,hρ⟩ := exists_freeBridge_below_wall hx hy f hP
  let s := tallBridgeUnitScale k/onScaleTime k^2
  let K := onScaleTime k^2/tallBridgeUnitScale k
  let E := (L'^ζ)^(2*β-7/8)
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) (tallBridgeUnitScale_pos hk).le
  have hS' : 0 ≤ s := div_nonneg (tallBridgeUnitScale_pos hk).le (sq_nonneg _)
  have hErr : 0 ≤ K*E := mul_nonneg hK (Real.rpow_nonneg (Real.rpow_nonneg
    (zero_le_one.trans (hC₀.trans hLarge)) _) _)
  have hScale : s*(K*E)=E := by
    have hd := tallBridgeUnitScale_pos hk
    have hT := sq_pos_of_pos (onScaleTime_pos hk)
    dsimp only [s,K]
    field_simp [(onScaleTime_pos hk).ne',hd.ne']
  have hTransfer := finiteBridgeQuantile_failure_of_two_couplings
    (r := ⌈(L'^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊) (t := t) (s := s) (e := K*E) hS' hErr γ m π hπL hπR ρ hρL hρR hρ
  rw [hScale] at hTransfer
  exact hTransfer.trans (add_le_add_left hπ _)

end
end AggarwalHuang
