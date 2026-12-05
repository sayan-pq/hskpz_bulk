module

public import HalfSpaceKPZ.Polymer.PoissonDysonStaircaseEntranceCell
public import HalfSpaceKPZ.Polymer.BrownianDysonEquallySpacedEntranceLimit
public import HalfSpaceKPZ.Polymer.PoissonDysonVaryingTest

/-! # The true floor-grid Poisson Dyson entrance from a consecutive start -/

noncomputable section
public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Bounded moving endpoint tests at the first positive floor-grid time
converge to the normalized Brownian entrance law from the actual
microscopic staircase, with no strictly ordered macroscopic start. -/
theorem tendsto_integral_poissonDysonFloorEndpointLaw_staircase_varying
    {m : ℕ} (hm : 0 < m) {t : ℝ≥0} (ht : 0 < t) (a : OYParticleConfiguration m) (ha : a.level = Fin.val)
    (F : ℕ → (Fin m → ℝ) → ℝ) (L : (Fin m → ℝ) → ℝ) (mF : ∀ N, Measurable (F N))
    {C : ℝ} (hF : ∀ N y, ‖F N y‖ ≤ C)
    (hFL : ∀ y, StrictMono y → Tendsto (fun N ↦ F N (poissonDysonRound N t y)) atTop (𝓝 (L y))) :
    Tendsto (fun N ↦ ∫ y, F N y ∂(poissonDysonFloorEndpointLaw hm N ht a : Measure (Fin m → ℝ)))
      atTop (𝓝 (∫ y, L y ∂(brownianDysonOrderedEntranceLaw (n := m) ht : Measure (Fin m → ℝ)))) := by
  let rate (N : ℕ) := poissonDysonFloorRate N 0 t
  have hT : 0 < (t:ℝ) := NNReal.coe_pos.mpr ht
  have hr : ∀ᶠ N in atTop, |(rate N:ℝ)*(t:ℝ)-(N:ℝ)*(t:ℝ)| ≤ 1 :=
    Eventually.of_forall fun N ↦ by
      simpa only [rate,NNReal.coe_zero,sub_zero] using poissonDysonFloorRate_clock_bound N ht
  have hP (y : Fin m → ℝ) : Tendsto (fun N ↦ poissonDysonCellDensityAtRate N (rate N) 0 t a y) atTop
      (𝓝 (brownianDysonOrderedEntranceDensity t y)) := by
    simpa only [Real.toNNReal_coe] using tendsto_poissonDysonCellDensity_staircase_atRate hT rate hr a ha y
  have hh := tendsto_integral_poissonDysonEndpointMeasure_varying_of_tendsto_atRate hm hT.le rate (fun _ ↦ a)
    (brownianDysonOrderedEntranceDensity t) (measurable_brownianDysonOrderedEntranceDensity t)
    (lintegral_brownianDysonOrderedEntranceDensity ht) (brownianDysonOrderedEntranceDensity_ne_top t)
    (fun y hy ↦ by simp [brownianDysonOrderedEntranceDensity,hy]) hP F L mF hF hFL
  have he (N : ℕ) : (poissonDysonFloorEndpointLaw hm N ht a : Measure (Fin m → ℝ)) =
      poissonDysonEndpointMeasure_atRate N (rate N) 0 t a := by
    rw [coe_poissonDysonFloorEndpointLaw,poissonDysonEndpointMeasure_atRate]
    have hstep (b : OYParticleConfiguration m) := oyPoissonDysonTransition_floorRate N ht a b
    simp only [NNReal.coe_zero,sub_zero] at hstep ⊢
    simp_rw [rate,hstep]
  simp_rw [he]
  exact hh

end HalfSpaceKPZ.Polymer
