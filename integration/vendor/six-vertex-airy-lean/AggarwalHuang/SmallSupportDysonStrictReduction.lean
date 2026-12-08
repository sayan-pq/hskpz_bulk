import AggarwalHuang.LongBridgeFixedTimeGaps
import SixVertexJams.ClosedBridgeExtension
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Removing strict initial particles from a small-support Dyson estimate
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

/-- It suffices to bound the open gap-failure event for strictly ordered
starting particles. A harmless decrease of the support constant covers
coincident initial particles by continuity. -/
theorem hasSmallSupportDysonGapBounds_of_strict
    (h : ∃ ρ > (0:ℝ), ∃ R > (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ x : strictChamber n, (∀ i, |x.val i| ≤ ρ*onScaleTime n^2) →
        dysonMotionMeasure (onScaleTime n) ⟨x.val,x.property.monotone⟩
          (spectralGapFailure n R ((Real.log (n:ℝ))^20)) ≤
          ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log (n:ℝ))^2))) :
    HasSmallSupportDysonGapBounds := by
  obtain ⟨ρ,hρ,R,hR,c,hc,h⟩ := h
  refine ⟨ρ/2,by positivity,R,hR,c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn₁
  intro x hx
  let τ := onScaleTime n
  let G := spectralGapFailure n R ((Real.log (n:ℝ))^20)
  let q := ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log (n:ℝ))^2))
  have hτ : 0 < τ := onScaleTime_pos (zero_lt_one.trans_le hn₁)
  let y (k : ℕ) := strictBridgeEndpointApprox x k
  let X (k : ℕ) : closedChamber n := ⟨(y k).val,(y k).property.monotone⟩
  have hX : Tendsto X atTop (𝓝 x) := tendsto_subtype_rng.mpr
    (tendsto_strictBridgeEndpointApprox x)
  have hL := (continuous_dysonMotionLaw hτ).continuousAt.tendsto.comp hX
  have hOpen : IsOpen G := isOpen_spectralGapFailure _ _ _
  have hLower := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL hOpen
  change dysonMotionMeasure τ x G ≤ _
  refine hLower.trans (liminf_le_of_frequently_le' ?_)
  have hN : Tendsto (fun k : ℕ => ((k:ℝ)+1)) atTop atTop := by
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hc' : Tendsto (fun k : ℕ => ((n:ℝ)+1)/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hRoom : 0 < (ρ/2)*τ^2 := by positivity
  apply Eventually.frequently
  filter_upwards [hc'.eventually_lt_const hRoom] with k hk
  change dysonMotionMeasure τ (X k) G ≤ q
  apply hn (y k)
  intro i
  change |x.val i+(i.val:ℝ)/((k:ℝ)+1)| ≤ ρ*τ^2
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
  rw [show ρ*τ^2 = (ρ/2)*τ^2+(ρ/2)*τ^2 by ring]
  refine (abs_add_le _ _).trans (add_le_add (hx i) ?_)
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))]
  exact (div_le_div_of_nonneg_right (by linarith only [hi]) (by positivity)).trans hk.le

end
end AggarwalHuang
