module

public import HalfSpaceKPZ.Polymer.L2PullbackContinuity
public import HalfSpaceKPZ.Probability.WickBridgeAverage

/-! # Strong convergence of white-noise pullbacks on Wick averages -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Pointwise strong convergence of noise-test isometries implies strong
convergence on every bounded mixture of white-noise Wick exponentials. -/
theorem tendsto_pullback_whiteNoiseWickAverage {D : Type*} [MeasurableSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] {f : D → NoiseTests} (hf : StronglyMeasurable f)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (T : ℕ → NoiseTests →ₗᵢ[ℝ] NoiseTests) (U : NoiseTests →ₗᵢ[ℝ] NoiseTests)
    (V : ℕ → Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw)
    (W : Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw)
    (hT : ∀ g, Tendsto (fun N ↦ T N g) atTop (𝓝 (U g)))
    (hV : ∀ N g,V N (whiteNoiseWickExpL2 g) = whiteNoiseWickExpL2 (T N g))
    (hW : ∀ g,W (whiteNoiseWickExpL2 g) = whiteNoiseWickExpL2 (U g)) :
    let Z := ∫ x, whiteNoiseWickExpL2 (f x) ∂μ
    Tendsto (fun N ↦ V N Z) atTop (𝓝 (W Z)) := by
  intro Z
  let G (N : ℕ) (x : D) := whiteNoiseWickExpL2 (T N (f x))
  let H (x : D) := whiteNoiseWickExpL2 (U (f x))
  have hI := integrable_whiteNoiseWickExpL2_comp hf hC
  have hGN (N : ℕ) : V N Z = ∫ x, G N x ∂μ := by
    change (V N).toContinuousLinearMap (∫ x, whiteNoiseWickExpL2 (f x) ∂μ) = _
    rw [← (V N).toContinuousLinearMap.integral_comp_comm hI]
    exact integral_congr_ae (ae_of_all _ fun x ↦ hV N (f x))
  have hHW : W Z = ∫ x,H x ∂μ := by
    change W.toContinuousLinearMap (∫ x, whiteNoiseWickExpL2 (f x) ∂μ) = _
    rw [← W.toContinuousLinearMap.integral_comp_comm hI]
    exact integral_congr_ae (ae_of_all _ fun x ↦ hW (f x))
  simp only [hGN,hHW]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ √(exp (C^2)))
  · exact Eventually.of_forall fun N ↦
      ((continuous_whiteNoiseWickExpL2.comp (T N).continuous).comp_stronglyMeasurable hf).aestronglyMeasurable
  · exact Eventually.of_forall fun N ↦ hC.mono fun x hx ↦ by
      change ‖whiteNoiseWickExpL2 (T N (f x))‖ ≤ _
      rw [← Real.sqrt_sq (norm_nonneg (whiteNoiseWickExpL2 (T N (f x)))),norm_sq_whiteNoiseWickExpL2,
        (T N).norm_map]
      exact Real.sqrt_le_sqrt (exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2))
  · exact integrable_const _
  · exact ae_of_all _ fun x ↦ continuous_whiteNoiseWickExpL2.continuousAt.tendsto.comp (hT (f x))

end HalfSpaceKPZ.Polymer
