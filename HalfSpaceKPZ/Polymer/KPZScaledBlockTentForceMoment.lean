module

public import HalfSpaceKPZ.Polymer.KPZScaledTentForceMoment
public import HalfSpaceKPZ.Probability.BrownianSoftBlockTentForceMoment

/-! # Capped interaction force moments at every scaled rank -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- At every rank, the actual soft Gibbs law bounds the first tent-weighted
force moment when the mean of the resampled prefix is capped at three pins. -/
theorem lintegral_kpzScaledBlockTentForce_cap_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (hc : 1 ≤ c)
    {M : ℝ} (hM : 0 ≤ M)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior m 0 a T
      let I := oySpatialTopBlockWindow m a T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT c)) :
    let v := (T/4)/((m:ℝ≥0)+1)
    let A := 2*M/(√2)
    let K := (A+1)/(v:ℝ)
    let C := (√(2*π*(v:ℝ)))⁻¹ / (gaussianReal 0 v).real (Icc (A+1) (A+2))
    (∫⁻ p in kpzScaledTentForceCap m a T M (gaussianVectorMean m),
      ENNReal.ofReal (kpzScaledAdjacentTentForce m a T c p) ∂μ.toMeasure) ≤ ENNReal.ofReal (exp K-1+exp K*C) := by
  intro v A K C
  apply lintegral_kpzScaledAdjacentTentForce_cap_le μ m a hT c (continuous_gaussianVectorMean m) hGibbs
  intro p h₀ h₁
  exact brownianSoftNearestLowerCompactKernel_block_tentForce_moment_le m
    (sqrt_pos.mpr two_pos) (by norm_num) hM hT c hc p h₀ h₁

end HalfSpaceKPZ.Polymer
