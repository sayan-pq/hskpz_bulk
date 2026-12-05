module

public import HalfSpaceKPZ.Polymer.OConnellYorFixedPinSheetChart
public import HalfSpaceKPZ.Polymer.OConnellYorEntranceBounds

/-! # Exact ranked entrance-mass brackets for the actual common-noise sheet tests -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Restart the actual ranked lines used by the full fixed-pin sheet test. -/
@[expose] def oyFixedPinRankedLines (N b n : ℕ) {a : ℝ} (ha : 0 < a) (ω : NoiseTests → ℝ) :
    ℕ → C(ℝ,ℝ) :=
  oyFiniteLineExtension (oyRankedRestartedRow n (oyFixedPinExponentLines N b ω) ha)

/-- The full fixed-pin free-energy increment is bracketed by two fixed-depth
ranked partition increments. The only random input is the mass already
retained by the two specified half-rays of the actual entrance clock. -/
theorem ae_oyFixedPinWickTest_lineEntrance_freeEnergy_bounds {N : ℕ} (hN : 0 < N) (b k l : ℕ)
    {a s r₁ r₂ y z γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hs₀ : 0 ≤ s)
    (hs : s < r₁) (hr : r₁ ≤ r₂) (hy : r₂ < y) (hz : y ≤ z) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      let f := oyFixedPinRankedLines N b (k+1+l) ha ω
      let H (u : ℝ) := log (oyFixedPinWickTest N b (k+1+l) (a+s) (a+u) ω)
      let D := (H z-H y+((N:ℝ)+(oyDiffusiveTemperature N)^2/2)*(z-y))/γ
      let S (r : ℝ) := (log (oyPartition 1 f 0 k r z)-log (oyPartition 1 f 0 k r y))/γ
      ∀ q : ℝ, 0 < q →
        q ≤ oyLineEntranceMass 1 f 0 k l s y (Ici r₁) →
        q ≤ oyLineEntranceMass 1 f 0 k l s z (Iic r₂) →
        S r₁+log q/γ ≤ D ∧ D ≤ S r₂-log q/γ := by
  have hsy := (hs.trans_le hr).trans hy
  filter_upwards [ae_oyFixedPinWickTest_logIncrement_ranked hN b (k+1+l) ha hs₀ hsy hz] with ω hω
  dsimp only at hω ⊢
  intro q hq hL hU
  let f := oyFixedPinRankedLines N b (k+1+l) ha ω
  have hB := oyPartition_lineEntrance_freeEnergy_bounds zero_lt_one f 0 k l hs hr hy hz hq hL hU
  simp only [div_one] at hB
  have hC : log (oyFixedPinWickTest N b (k+1+l) (a+s) (a+z) ω)-
      log (oyFixedPinWickTest N b (k+1+l) (a+s) (a+y) ω)+
      ((N:ℝ)+(oyDiffusiveTemperature N)^2/2)*(z-y) =
      log (oyPartition 1 f 0 (k+1+l) s z)-log (oyPartition 1 f 0 (k+1+l) s y) := by
    change _ = log (oyPartition 1 (oyFixedPinRankedLines N b (k+1+l) ha ω) 0 (k+1+l) s z)-
      log (oyPartition 1 (oyFixedPinRankedLines N b (k+1+l) ha ω) 0 (k+1+l) s y)
    change _ = log (oyPartition 1 f 0 (k+1+l) s z)-log (oyPartition 1 f 0 (k+1+l) s y) -
      ((N:ℝ)+(oyDiffusiveTemperature N)^2/2)*(z-y) at hω
    linarith only [hω]
  rw [hC]
  have hLow := div_le_div_of_nonneg_right hB.1 hγ.le
  have hUp := div_le_div_of_nonneg_right hB.2 hγ.le
  exact ⟨by simpa only [add_div] using hLow,
    by simpa only [sub_div] using hUp⟩

end HalfSpaceKPZ.Polymer
