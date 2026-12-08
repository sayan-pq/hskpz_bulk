import AggarwalHuang.RadialFarCountTransfer

/-! # Full far-arm mass controls every finite native truncation -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem radial_far_interval_integrable_integral_norm_le
    (K : ℝ → ℂ) (R : ℝ) (left : Bool) {a b : ℝ} (hab : a ≤ b)
    (hSide : if left then b ≤ -R else R ≤ a)
    (hI : IntegrableOn K (radialFarArm R left) volume) :
    IntervalIntegrable K volume a b ∧
      0 ≤ (∫ r in a..b,‖K r‖) ∧
      (∫ r in a..b,‖K r‖) ≤ (∫ r in radialFarArm R left,‖K r‖) ∧
      ‖∫ r in a..b,K r‖ ≤ (∫ r in radialFarArm R left,‖K r‖) := by
  have hSub : Ioo a b ⊆ radialFarArm R left := by
    intro r hr
    cases left
    · change R < r
      exact (show R ≤ a from hSide).trans_lt hr.1
    · change r < -R
      exact hr.2.trans_le (show b ≤ -R from hSide)
  have hInt : IntervalIntegrable K volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hI.mono_set hSub)
  have hB : (∫ r in a..b,‖K r‖) ≤ (∫ r in radialFarArm R left,‖K r‖) := by
    rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hI.norm (ae_of_all _ fun r => norm_nonneg (K r)) hSub.eventuallyLE
  have hNonneg : 0 ≤ (∫ r in a..b,‖K r‖) := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg (fun r => norm_nonneg (K r))
  exact ⟨hInt,hNonneg,hB,(intervalIntegral.norm_integral_le_integral_norm hab).trans hB⟩

theorem radial_far_vanishing_mass_integrals_on_moving_intervals
    {α : Type*} {l : Filter α} (K : α → ℝ → ℂ) (R : ℝ) (left : Bool)
    (hI : ∀ᶠ q in l,IntegrableOn (K q) (radialFarArm R left) volume)
    (hMass : Tendsto (fun q => ∫ r in radialFarArm R left,‖K q r‖) l (𝓝 0))
    (a b : α → ℝ)
    (hIntervals : ∀ᶠ q in l,a q ≤ b q ∧ (if left then b q ≤ -R else R ≤ a q)) :
    (∀ᶠ q in l,IntervalIntegrable (K q) volume (a q) (b q)) ∧
    Tendsto (fun q => ∫ r in a q..b q,‖K q r‖) l (𝓝 0) ∧
    Tendsto (fun q => ∫ r in a q..b q,K q r) l (𝓝 0) := by
  have hData : ∀ᶠ q in l,
      IntervalIntegrable (K q) volume (a q) (b q) ∧
      0 ≤ (∫ r in a q..b q,‖K q r‖) ∧
      (∫ r in a q..b q,‖K q r‖) ≤ (∫ r in radialFarArm R left,‖K q r‖) ∧
      ‖∫ r in a q..b q,K q r‖ ≤ (∫ r in radialFarArm R left,‖K q r‖) := by
    filter_upwards [hI,hIntervals] with q hq hBounds
    exact radial_far_interval_integrable_integral_norm_le (K q) R left hBounds.1 hBounds.2 hq
  exact ⟨hData.mono fun _ h => h.1,
    squeeze_zero' (hData.mono fun _ h => h.2.1) (hData.mono fun _ h => h.2.2.1) hMass,
    squeeze_zero_norm' (hData.mono fun _ h => h.2.2.2) hMass⟩

end
end AggarwalHuang
