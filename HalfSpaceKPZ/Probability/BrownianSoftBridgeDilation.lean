module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAffineShift

/-! # Brownian space-time dilation of soft finite bridge blocks -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

/-- Scale the common clock, amplitude and affine centering of every rank. -/
@[expose] def scaledAffineBrownianBridgeFamily (n : ℕ) (c : ℝ≥0) (d e : ℝ)
    (f : BrownianBridgeFamily n) : BrownianBridgeFamily n :=
  fun i ↦ scaledAffineBridgePath c d e (f i)

theorem measurable_scaledAffineBrownianBridgeFamily (n : ℕ) (c : ℝ≥0) (d e : ℝ) :
    Measurable (scaledAffineBrownianBridgeFamily n c d e) :=
  Measurable.of_eval fun i ↦ (measurable_scaledAffineBridgePath c d e).comp (measurable_pi_apply i)

@[expose] def exponentialBridgeHamiltonian : C(ℝ,ℝ) := ⟨Real.exp,Real.continuous_exp⟩

theorem scaledExponentialBridgeHamiltonian_nonneg (c : ℝ≥0) (x : ℝ) :
    0 ≤ scaledExponentialBridgeHamiltonian c x :=
  mul_nonneg (sq_nonneg _) (exp_nonneg _)

/-- Latitude for the diffusion under an independent height and clock
scale. In the KPZ normalization the clock/height-squared ratio is two. -/
@[expose] def scaledPrefactorExponentialBridgeHamiltonian (κ : ℝ) (c : ℝ≥0) : C(ℝ,ℝ) :=
  κ • scaledExponentialBridgeHamiltonian c

theorem scaledPrefactorExponentialBridgeHamiltonian_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (c : ℝ≥0) (x : ℝ) :
    0 ≤ scaledPrefactorExponentialBridgeHamiltonian κ c x :=
  mul_nonneg hκ (scaledExponentialBridgeHamiltonian_nonneg c x)

theorem map_withDensity_comp_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : Measurable f) (hMap : μ.map f = ν)
    {W₀ : X → ℝ≥0∞} {W : Y → ℝ≥0∞} (hW : Measurable W) (hComp : ∀ x, W (f x) = W₀ x) :
    (μ.withDensity W₀).map f = ν.withDensity W := by
  ext S hS
  rw [Measure.map_apply hf hS,withDensity_apply _ (hf hS),withDensity_apply _ hS,
    ← hMap,Measure.restrict_map hf hS,lintegral_map hW hf]
  exact lintegral_congr (fun x ↦ (hComp x).symm)

end HalfSpaceKPZ
