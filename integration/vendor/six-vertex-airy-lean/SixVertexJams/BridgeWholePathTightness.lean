import SixVertexJams.BridgeWholePathGeometry
import SixVertexJams.BlockWindowTightness

/-!
# Tightness of the full Brownian paths up to coalescing endpoints
-/

namespace SixVertexJams.Dyson

open Set Filter MeasureTheory Brownian LineEnsemble
open scoped Topology ENNReal

noncomputable section

set_option maxHeartbeats 2100000 in
/-- The compact interior cuts and the two endpoint estimates together
control the entire path law for approximating strictly ordered bridges. -/
theorem isTight_nonintersectingUnitBridgeLaw_of_tendsto_closed {m : ℕ}
    {xs ys : ℕ → strictChamber (m + 1)} {x y : closedChamber (m + 1)}
    (hx : Tendsto (fun i => (xs i).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun i => (ys i).val) atTop (𝓝 y.val)) :
    IsTightMeasureSet (range fun i => (nonintersectingUnitBridgeLaw (xs i) (ys i) : Measure (Block m))) := by
  apply isTightMeasureSet_of_eventual_block_good
  intro η hη ρ hρ
  let η₂ := η / 2
  let η₄ := η₂ / 2
  let η₈ := η₄ / 2
  let ζ := min η₈ 1
  have h₂ : 0 < η₂ := ENNReal.half_pos hη.ne'
  have h₄ : 0 < η₄ := ENNReal.half_pos h₂.ne'
  have hζ : 0 < ζ := lt_min (ENNReal.half_pos h₄.ne') zero_lt_one
  have hζ1 : ζ ≤ 1 := min_le_right _ _
  have hζ8 : ζ ≤ η₈ := min_le_left _ _
  have hZeroOne : unitTimeOne ≠ unitTimeZero := by
    intro h
    have hh : (1 : ℝ) = 0 := congrArg Subtype.val h
    exact one_ne_zero hh
  have hρ₃ : 0 < ρ / 3 := by positivity
  obtain ⟨δₗ, hδₗ, hL⟩ := exists_uniform_ascending_endpointOscillation_bound xs ys x y hx hy
    unitTimeZero (Or.inl rfl) hρ₃ hζ
  obtain ⟨δᵤ, hδᵤ, hU⟩ := exists_uniform_ascending_endpointOscillation_bound xs ys x y hx hy
    unitTimeOne (Or.inr rfl) hρ₃ hζ
  simp only [ite_true, if_neg hZeroOne] at hL hU
  let δ := min δₗ δᵤ
  have hδ : 0 < δ := lt_min hδₗ hδᵤ
  obtain ⟨l, hab, ha, hb⟩ := exists_close_rationalBridgeEnds hδ
  let a := rationalBridgeTime 0 l
  let b := rationalBridgeTime l 0
  let cut := @bridgeFamilyInterior (m + 1) a b hab.le
  obtain ⟨C, hC, -, hCut⟩ := exists_eventually_compact_ordered_interiorCut 0 l l 0 hab hx hy hζ hζ1
  obtain ⟨R, hR, d, hd, hG⟩ := exists_blockGoodAtScale_of_isCompact hC hρ
  let Q := max R (max ‖x.val‖ ‖y.val‖ + ρ / 3)
  let q := min (δ / 2) (d * ((b : ℝ) - a))
  have hq : 0 < q := lt_min (by positivity)
    (mul_pos hd (sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab)))
  refine ⟨Q, hR.trans (le_max_left _ _), q, hq, ?_⟩
  let Eₗ := endpointOscillationBad unitTimeZero x.val δₗ (ρ / 3)
  let Eᵤ := endpointOscillationBad unitTimeOne y.val δᵤ (ρ / 3)
  let E := cut ⁻¹' Cᶜ
  have hCover : (blockGoodAtScale Q q ρ)ᶜ ⊆ (Eₗ ∪ Eᵤ) ∪ E := by
    intro Z hz
    by_contra! hbZ
    have hBadₗ : Z ∉ endpointOscillationBad unitTimeZero x.val δ (ρ / 3) := by
      rintro ⟨j, t, ht, ht'⟩
      exact hbZ (Or.inl (Or.inl ⟨j, t, ht.trans_le (min_le_left _ _), ht'⟩))
    have hBadᵤ : Z ∉ endpointOscillationBad unitTimeOne y.val δ (ρ / 3) := by
      rintro ⟨j, t, ht, ht'⟩
      exact hbZ (Or.inl (Or.inr ⟨j, t, ht.trans_le (min_le_right _ _), ht'⟩))
    have hcZ : cut Z ∈ C := by
      by_contra h
      exact hbZ (Or.inr h)
    exact hz (bridgeWholePath_bounds hab Z x.val y.val hδ hd hρ hR ha hb hBadₗ hBadᵤ (hG hcZ))
  filter_upwards [hL, hU, hCut] with i hLi hUi hCi
  let μ := (nonintersectingUnitBridgeLaw (xs i) (ys i) : Measure (Block m))
  change μ (blockGoodAtScale Q q ρ)ᶜ ≤ η
  calc
    _ ≤ μ ((Eₗ ∪ Eᵤ) ∪ E) := measure_mono hCover
    _ ≤ (μ Eₗ + μ Eᵤ) + μ E :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (ζ + ζ) + (ζ + ζ + ζ) := add_le_add (add_le_add hLi hUi) hCi
    _ ≤ η := by
      have h₈ : η₈ + η₈ = η₄ := ENNReal.add_halves _
      have h₄ : η₄ + η₄ = η₂ := ENNReal.add_halves _
      have hA : η₈ ≤ η₄ := by
        rw [← h₈]
        exact le_self_add
      have hB : η₄ ≤ η₂ := by
        rw [← h₄]
        exact le_self_add
      have hL : ζ + ζ ≤ η₂ := (add_le_add hζ8 hζ8).trans (h₈.le.trans hB)
      have hU : ζ + ζ + ζ ≤ η₂ := by
        calc
          _ ≤ η₈ + η₈ + η₈ := add_le_add (add_le_add hζ8 hζ8) hζ8
          _ = η₄ + η₈ := by rw [h₈]
          _ ≤ η₄ + η₄ := add_le_add_right hA _
          _ = η₂ := h₄
      exact (add_le_add hL hU).trans (ENNReal.add_halves η).le

end

end SixVertexJams.Dyson
