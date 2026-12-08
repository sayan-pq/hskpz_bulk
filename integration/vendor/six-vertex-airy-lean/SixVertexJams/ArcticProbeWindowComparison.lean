import SixVertexJams.ArcticProbeWeakLimit
import SixVertexJams.WeakProbeWindowLimit
import SixVertexJams.TwoSidedBrownianSymmetry

/-!
# Window expectations for the finite arctic probe
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Spectral Brownian
open scoped ENNReal Topology

noncomputable section

def arcticProbeHeightPath (P : Parameters) {n : ℕ} (u : ℝ) (σ : Configuration (n + 1)) :
    ContinuousPath :=
  probeHeightPath P σ u (probeVerticalScale P n u) (probeTimeScale P n u) (probeRowCenter P n u)

def arcticProbeHeightLaw (P : Parameters) (n : ℕ) (u : ℝ) : ProbabilityMeasure ContinuousPath :=
  ⟨(Configuration.probabilityMeasure P.weights (n + 1)).map (arcticProbeHeightPath P u),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

def arcticProbeLogNormalization (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) (r : ℝ) : ℝ :=
  probeNormalizationExponent P n u (continuumProbeTilt P n u r) (arcticProbeAnchor P n hu).val

def arcticProbeWindowCuts (P : Parameters) (n : ℕ) (u T : ℝ) : Finset (Fin (n + 1)) :=
  probeWindowCuts n (probeTimeScale P n u) (probeRowCenter P n u) T

def arcticProbeInputs (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u)
    (σ : Configuration (n + 1)) (x : Fin (n + 1) → ℕ) : ContinuousPath × ContinuousPath :=
  (arcticProbeHeightPath P u σ,
    anchoredProbePath P.weights u (probeVerticalScale P n u)
      (probeTimeScale P n u) (probeRowCenter P n u) (arcticProbeAnchor P n hu) x)

theorem arcticProbeInputLaw_eq_map (P : Parameters) (n : ℕ) {u r : ℝ}
    (hu : 0 < u) (hr : 0 < r) :
    let μ := Configuration.probabilityMeasure P.weights (n + 1)
    let k := continuumProbeTilt P n u r
    let a := arcticProbeAnchor P n hu
    let ν := inhomogeneousProbeMeasure P.weights (anchorRowTilt a u k)
      (anchorRowTilt_pos a hu (add_pos hu (continuumProbeTilt_pos P n hu hr)))
    (arcticProbeHeightLaw P n u : Measure ContinuousPath).prod
      (arcticAnchoredProbePathLaw P n hu hr : Measure ContinuousPath) =
      (μ.prod ν).map (fun z => arcticProbeInputs P n hu z.1 z.2) := by
  intro μ k a ν
  change (Measure.map (arcticProbeHeightPath P u) μ).prod
    (Measure.map (anchoredProbePath P.weights u (probeVerticalScale P n u)
      (probeTimeScale P n u) (probeRowCenter P n u) a) ν) = _
  rw [Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem arcticProbeIntegrand_window_sandwich (P : Parameters) (n : ℕ) {u r T : ℝ}
    (hu : 0 < u) (hr : 0 < r) (hT : 0 ≤ T)
    (hS : (arcticProbeWindowCuts P n u T).Nonempty)
    (hS' : (arcticProbeWindowCuts P n u (T + 1)).Nonempty)
    (hMesh : (probeTimeScale P n u)⁻¹ ≤ 1)
    (hL : 0 ≤ probeRowCenter P n u - probeTimeScale P n u * T)
    (hR : probeRowCenter P n u + probeTimeScale P n u * T < n)
    (σ : Configuration (n + 1)) (x : Fin (n + 1) → ℕ) :
    let k := continuumProbeTilt P n u r
    let a := arcticProbeAnchor P n hu
    let e := arcticProbeLogNormalization P n hu r
    normalizedProbeIntegrand P u k a _ hS σ x ≤
      pathWindowExp r T (e, arcticProbeInputs P n hu σ x) ∧
    pathWindowExp r T (e, arcticProbeInputs P n hu σ x) ≤
      normalizedProbeIntegrand P u k a _ hS' σ x := by
  intro k a e
  let Q := probeVerticalScale P n u
  let H := probeTimeScale P n u
  let c := probeRowCenter P n u
  let f := probeHeightPath P σ u Q H c
  let w := anchoredProbePath P.weights u Q H c a x
  have hQ := probeVerticalScale_pos P n hu
  have hH := probeTimeScale_pos P n hu
  have hkQ : k * Q = r := by
    unfold k
    rw [continuumProbeTilt_eq_div_vertical, div_mul_cancel₀ _ hQ.ne']
  have hPeak₁ := probeGridMaximum_le_pathWindowMaximum f w hS
  have hPeak₂ := pathWindowMaximum_le_probeGridMaximum P σ x u Q c a hH hT
    (add_le_add_left hMesh _) hL hR hS'
  have hG (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
      normalizedProbeIntegrand P u k a S hS σ x =
        Real.exp (e + r * probeGridMaximum H c f w S hS) :=
    normalizedProbeIntegrand_eq_grid P hQ hH.ne' hkQ c a S hS σ x
  change _ ≤ Real.exp (e + r * pathWindowMaximum T f w) ∧
    Real.exp (e + r * pathWindowMaximum T f w) ≤ _
  rw [hG _ hS, hG _ hS']
  exact ⟨Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left hPeak₁ hr.le) _),
    Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left hPeak₂ hr.le) _)⟩

set_option maxHeartbeats 1800000 in
theorem lintegral_pathWindowExp_driftedProbeLaw (r : ℝ) (hr : 0 ≤ r) {T : ℝ} (hT : 0 ≤ T)
    (μ : ProbabilityMeasure ContinuousPath) :
    (∫⁻ z, ENNReal.ofReal (pathWindowExp r T (-r ^ 3 / 3, z))
      ∂(μ : Measure ContinuousPath).prod (driftedProbeBrownianLaw r)) =
      ∫⁻ f, truncatedContinuumProbe twoSidedBrownianMeasure r T f ∂(μ : Measure ContinuousPath) := by
  let B := twoSidedBrownianMeasure
  let d := driftedProbeBrownianPath r
  have hd : Measurable d := (continuous_driftedProbeBrownianPath r).measurable
  have hNeg : Measurable (fun p : ContinuousPath => -p) := continuous_neg.measurable
  have hd' : Measurable (fun p : ContinuousPath => d (-p)) := hd.comp hNeg
  have hb : B.map (fun p : ContinuousPath => -p) = B := twoSidedBrownianMeasure_map_neg
  have hMap : (μ : Measure ContinuousPath).prod (B.map d) =
      ((μ : Measure ContinuousPath).prod B).map (Prod.map id (fun p => d (-p))) := by
    have he : B.map d = B.map (fun p => d (-p)) := by
      change B.map d = B.map (d ∘ fun p : ContinuousPath => -p)
      rw [← Measure.map_map hd hNeg, hb]
    rw [he]
    simpa only [Measure.map_id] using Measure.map_prod_map (μ : Measure ContinuousPath) B
      (measurable_id (α := ContinuousPath)) hd'
  let F (z : ContinuousPath × ContinuousPath) := ENNReal.ofReal (pathWindowExp r T (-r ^ 3 / 3, z))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((continuous_pathWindowExp r hT).comp (continuous_const.prodMk continuous_id)).measurable
  change (∫⁻ z, F z ∂(μ : Measure ContinuousPath).prod (B.map d)) = _
  rw [hMap, lintegral_map hF (measurable_id.prodMap hd'),
    ← lintegral_continuumProbeWindowValue r hr hT]
  apply lintegral_congr
  intro z
  unfold F pathWindowExp continuumProbeWindowValue pathWindowMaximum
  congr 3
  apply congrArg (fun x : ℝ => r * x)
  apply congrArg iSup
  funext t
  change z.1 t - d (-z.2) t = continuumProbeHeight r z t
  simp [d, driftedProbeBrownianPath, probeLeftDrift, continuumProbeHeight, sub_add_eq_sub_sub]

end

end SixVertexJams.Probe
