module

public import HalfSpaceKPZ.Polymer.BrownianTodaEndpointDisintegration

/-! # Nonnegative weighted tests of the pinned Toda bridge -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Undo the normalization of the soft pinned law when integrating an
arbitrary nonnegative measurable test. -/
theorem lintegral_brownianTodaPinned_weighted {n : ℕ} {T : ℝ≥0} (H : C(ℝ,ℝ))
    (hH : ∀ q, 0 ≤ H q) (x y : Fin (n+1) → ℝ)
    (f : BrownianBridgeFamily (n+1) → ℝ≥0∞) (mf : Measurable f) :
    let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
    (∫⁻ p, ENNReal.ofReal (brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p))*
      f (brownianTodaPinnedPaths T x y p) ∂μ) = ENNReal.ofReal (brownianTodaBridgeMass T H x y)*
      ∫⁻ p, f p ∂brownianSoftBridgeWindowLaw T H 1 x y := by
  let D := BrownianBridgeFamily (n+1)
  let μ : Measure D := Measure.pi fun _ ↦ brownianPathLaw
  let B := brownianTodaPinnedPaths T x y
  let W (p : D) := ENNReal.ofReal (brownianTodaRealWeight T H p)
  let Q := (μ.map B).withDensity W
  have mB := measurable_brownianTodaPinnedPaths T x y
  have mW : Measurable W := (measurable_brownianTodaRealWeight T H).ennreal_ofReal
  have hP : (Measure.pi fun i ↦ scaledBrownianBridgeReferenceMeasure 1 T (x i) (y i)) = μ.map B := by
    rw [show μ.map B = _ from Measure.pi_map_pi fun i ↦
      (measurable_brownianBridgePath T (x i) (y i)).aemeasurable]
    have hs (i : Fin (n+1)) : scaledBrownianBridgePath 1 T (x i) (y i) =
        brownianBridgePath T (x i) (y i) := by
      funext p
      unfold scaledBrownianBridgePath
      simp
    simp only [scaledBrownianBridgeReferenceMeasure,hs]
  have hQ : brownianSoftBridgeWindowLaw T H 1 x y = (Q univ)⁻¹ • Q := by
    unfold brownianSoftBridgeWindowLaw
    rw [hP,show brownianSoftBridgeChainWeight T H = W from funext (brownianSoftBridgeChainWeight_eq_ofReal T H)]
  have hMass : Q univ = ENNReal.ofReal (brownianTodaBridgeMass T H x y) := by
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_map mW mB]
    have hI : Integrable (fun p : D ↦ brownianTodaRealWeight T H (B p)) μ := Integrable.of_bound
      ((measurable_brownianTodaRealWeight T H).comp mB).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        have hPos := brownianTodaRealWeight_pos T H (B p)
        rw [Real.norm_eq_abs,abs_of_pos hPos]
        unfold brownianTodaRealWeight
        exact Finset.prod_le_one₀ (fun _ _ ↦ (exp_pos _).le)
          (fun _ _ ↦ exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hH _))))
    exact (ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun p ↦ (brownianTodaRealWeight_pos T H (B p)).le)).symm
  have hTest : (∫⁻ p, f p ∂Q) = ∫⁻ p, W (B p)*f (B p) ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ mW mf,lintegral_map (mW.mul mf) mB]
    rfl
  change (∫⁻ p, W (B p)*f (B p) ∂μ) = _
  have hNZ : Q univ ≠ 0 := hMass.symm ▸ ENNReal.ofReal_ne_zero_iff.mpr (brownianTodaBridgeMass_pos T H hH x y)
  have hTop : Q univ ≠ ⊤ := hMass.symm ▸ ENNReal.ofReal_ne_top
  rw [← hTest,hQ,lintegral_smul_measure,← hMass,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel hNZ hTop,one_mul]

end HalfSpaceKPZ.Polymer
