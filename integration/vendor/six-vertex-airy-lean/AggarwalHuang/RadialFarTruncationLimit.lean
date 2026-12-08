import AggarwalHuang.RadialFarVanishingIntervals

/-! # Both usual finite radial truncations inherit vanishing full-arm mass -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem radial_far_vanishing_mass_on_canonical_truncations
    (K : ℝ → ℝ → ℂ) (R : ℝ) (left : Bool)
    (hI : ∀ᶠ T in atTop,IntegrableOn (K T) (radialFarArm R left) volume)
    (hMass : Tendsto (fun T => ∫ r in radialFarArm R left,‖K T r‖) atTop (𝓝 0)) :
    let a := fun T => if left then -T else R
    let b := fun T => if left then -R else T
    (∀ᶠ T in atTop,IntervalIntegrable (K T) volume (a T) (b T)) ∧
    Tendsto (fun T => ∫ r in a T..b T,‖K T r‖) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ r in a T..b T,K T r) atTop (𝓝 0) := by
  intro a b
  apply radial_far_vanishing_mass_integrals_on_moving_intervals K R left hI hMass a b
  filter_upwards [eventually_ge_atTop R] with T hT
  cases left
  · exact ⟨hT,le_rfl⟩
  · exact ⟨neg_le_neg hT,le_rfl⟩

end
end AggarwalHuang
