import AHPortCompat
import SixVertexJams.HermitianSpectralBridgeTransition
import SixVertexJams.RationalBridgeTimes

/-!
# Matching the first observation of the two pinned path laws
-/

namespace SixVertexJams.Dyson

open Brownian MeasureTheory BoundedContinuousFunction
open scoped BoundedContinuousFunction ENNReal NNReal

noncomputable section

theorem hermitianBridgeFamilyMeasure_map_rationalTime {n : ℕ} (a b : ℕ) :
    (hermitianBridgeFamilyMeasure n).map (observeBridgeFamily (rationalBridgeTime a b)) =
    (zeroClosedBridgeLaw n : Measure (BridgeFamily n)).map (observeBridgeFamily (rationalBridgeTime a b)) := by
  let t := rationalBridgeTime a b
  let O := observeBridgeFamily (n := n) t
  let μ := hermitianBridgeFamilyMeasure n
  let ν := (zeroClosedBridgeLaw n : Measure (BridgeFamily n))
  have hO : Measurable O := (continuous_observeBridgeFamily t).measurable
  have ht : (t : ℝ) < 1 := rationalBridgeTime_lt_one a b
  have hst : unitTimeZero < t := rationalBridgeTime_pos a b
  haveI : IsProbabilityMeasure (μ.map O) := Measure.isProbabilityMeasure_map hO.aemeasurable
  haveI : IsProbabilityMeasure (ν.map O) := Measure.isProbabilityMeasure_map hO.aemeasurable
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure (μ := μ.map O) (ν := ν.map O)
  intro f
  let g : (Fin n → ℝ) →ᵇ ℝ :=
    ⟨⟨fun x => (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩, f.map_bounded'⟩
  have hg (x : Fin n → ℝ) : 0 ≤ g x := (f x).property
  have hT := exists_rationalBridgeTime_suffix_zero a b
  obtain ⟨i, j, hij⟩ := hT
  let one : BridgeFamily n →ᵇ ℝ := 1
  have hμ := integral_hermitianBridgeFamily_product_suffix hst ht one g
  have hν := integral_zeroBridge_product_suffix hst ht i j hij one g (fun _ => zero_le_one) hg
  let v := bridgeOneStepVariance unitTimeZero t
  let c := bridgeOneStepScale unitTimeZero t
  let hc := bridgeOneStepScale_nonneg unitTimeZero t
  let H (p : BridgeFamily n) := ∫ z, g z ∂dysonMotionMeasure v
    (scaleChamberPoint c hc (orderedVector (observeBridgeFamily unitTimeZero p)))
  change (∫ p, 1 * g (O p) ∂μ) = ∫ p, 1 * H p ∂μ at hμ
  change (∫ p, 1 * g (O p) ∂ν) = ∫ p, 1 * H p ∂ν at hν
  simp only [one_mul] at hμ hν
  let H₀ := ∫ z, g z ∂dysonMotionMeasure v (zeroChamberPoint n)
  have hZ (p : BridgeFamily n) (hp : observeBridgeFamily unitTimeZero p = 0) : H p = H₀ := by
    dsimp only [H, H₀]
    have hZero : orderedVector (0 : Fin n → ℝ) = zeroChamberPoint n :=
      orderedVector_eq_of_monotone _ (zeroChamberPoint n).prop
    rw [hp, hZero]
    have he : scaleChamberPoint c hc (zeroChamberPoint n) = zeroChamberPoint n := by
      apply Subtype.ext
      funext k
      change c * 0 = 0
      exact mul_zero c
    rw [he]
  have hμ' : (∫ p, H p ∂μ) = H₀ := by
    rw [integral_congr_ae (show H =ᵐ[μ] (fun _ => H₀) from by
      filter_upwards [hermitianBridgeFamilyMeasure_endpoints_ae n] with p hp
      exact hZ p hp.1)]
    simp
  have hν' : (∫ p, H p ∂ν) = H₀ := by
    rw [integral_congr_ae (show H =ᵐ[ν] (fun _ => H₀) from by
      filter_upwards [closedNonintersectingUnitBridgeLaw_endpoints_ae (zeroChamberPoint n)
        (zeroChamberPoint n)] with p hp
      exact hZ p hp.1)]
    simp
  apply (ENNReal.toReal_eq_toReal_iff' (lintegral_lt_top_of_nnreal (μ.map O) f).ne
    (lintegral_lt_top_of_nnreal (ν.map O) f).ne).mp
  rw [toReal_lintegral_coe_eq_integral f (μ.map O), toReal_lintegral_coe_eq_integral f (ν.map O)]
  change (∫ x, g x ∂μ.map O) = ∫ x, g x ∂ν.map O
  rw [integral_map hO.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hO.aemeasurable g.continuous.aestronglyMeasurable, hμ, hν, hμ', hν']

end

end SixVertexJams.Dyson
