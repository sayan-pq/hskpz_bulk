import SixVertexJams.ProbeBridgePrefixLimit
import SixVertexJams.BrownianPrefixBridge

/-!
# Identification of the conditioned probe prefix limit

The prefix measured in its own variance scale has a Gaussian likelihood.
Rescaling it back to the full interval gives the Brownian bridge prefix.
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology ENNReal

noncomputable section

theorem gaussianDensity_eq_gaussianPDFReal {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    gaussianDensity r x = gaussianPDFReal 0 r.toNNReal x := by
  rw [gaussianDensity, gaussianPDFReal, Real.coe_toNNReal _ hr, sub_zero, div_eq_mul_inv, mul_comm]

theorem gaussianBridgeWeight_eq_gaussianPDFReal (b : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    gaussianBridgeWeight b r x =
    gaussianPDFReal 0 r.toNNReal (b - x) / gaussianPDFReal 0 1 b := by
  rw [gaussianBridgeWeight, ← gaussianDensity_scale hr,
    ← gaussianDensity_eq_gaussianPDFReal hr.le,
    show gaussianPDFReal 0 1 b = gaussianDensity 1 b by
      simpa using (gaussianDensity_eq_gaussianPDFReal (by norm_num : (0 : ℝ) ≤ 1) b).symm]
  have h := (Real.sqrt_pos.mpr hr).ne'
  field_simp [h]

/-- The Brownian prefix reweighting in its own scale maps to the exact
Brownian bridge prefix law in the full bridge scale. -/
theorem brownianWeightedPrefix_map_scale (b : ℝ) {r : ℝ} (hr : 0 < r) :
    (brownianWeightedPrefix b r).map (fun p : UnitPath => Real.sqrt (1 - r) • p) =
      weightedBrownianPrefixLaw (1 - r) b := by
  unfold brownianWeightedPrefix weightedBrownianPrefixLaw
  congr 2
  ext p
  rw [gaussianBridgeWeight_eq_gaussianPDFReal b hr]
  rw [gaussianPrefixLikelihood, show 1 - (1 - r) = r by ring]

theorem brownianWeightedPrefix_isProbabilityMeasure (b : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    IsProbabilityMeasure (brownianWeightedPrefix b r) := by
  haveI := weightedBrownianPrefixLaw_isProbabilityMeasure
    (sub_nonneg.mpr hr.2.le) (by linarith only [hr.1] : 1 - r < 1) b
  haveI : IsProbabilityMeasure ((brownianWeightedPrefix b r).map
      (fun p : UnitPath => Real.sqrt (1 - r) • p)) := by
    rw [brownianWeightedPrefix_map_scale b hr.1]
    infer_instance
  have hf : Continuous (fun p : UnitPath => Real.sqrt (1 - r) • p) := continuous_id.const_smul (Real.sqrt (1 - r))
  exact Measure.isProbabilityMeasure_of_map hf.measurable.aemeasurable

/-- The Brownian bridge prefix standardized by the length of the prefix. -/
def brownianStandardPrefixLaw (b : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) : ProbabilityMeasure UnitPath :=
  ⟨brownianWeightedPrefix b r, brownianWeightedPrefix_isProbabilityMeasure b hr⟩

/-- Weak convergence of the actual conditioned walk prefix when both
the prefix and the remaining intervals have positive asymptotic proportions. -/
theorem tendsto_scaledScalarBridgePrefixLaw (W : Weights) {K : Set ℝ} (hK : IsCompact K)
    (hPos : K ⊆ Ioi 0) (lam : ℕ → ℝ) (l m d : ℕ → ℕ) (hlam : ∀ j, 0 < lam j)
    (hn : ∀ j, 0 < l j + m j) (hLam : ∀ᶠ j in atTop, lam j ∈ K)
    (hL : Tendsto l atTop atTop) (hM : Tendsto m atTop atTop) {b r : ℝ} (hr : r ∈ Ioo 0 1)
    (hR : Tendsto (fun j => (m j : ℝ) / ((l j + m j : ℕ) : ℝ)) atTop (𝓝 r))
    (hB : Tendsto (fun j => standardizedEndpoint W (lam j) (l j + m j) (d j)) atTop (𝓝 b)) :
    Tendsto (fun j => scaledScalarBridgePrefixLaw W (hlam j) (hn j) (d j))
      atTop (𝓝 (brownianStandardPrefixLaw b hr)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  exact tendsto_scalarBridgePrefix_test W hK hPos lam l m d hlam hn hLam hL hM hr hR hB

end

end SixVertexJams.Probe
