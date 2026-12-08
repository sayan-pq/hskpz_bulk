import SixVertexJams.ArcticProbeMeanVariance
import SixVertexJams.AnchoredProbeWeakLimit
import SixVertexJams.ContinuousWindowConvergence

/-!
# The continuum noise in the anchored six-vertex probe
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Spectral Brownian
open scoped Topology ENNReal

noncomputable section

/-- The deterministic drift to the left of the anchor. -/
def probeLeftDrift (r : ℝ) : ContinuousPath :=
  ⟨fun t => 2 * r * max (-t) 0, continuous_const.mul (continuous_id.neg.max continuous_const)⟩

/-- The limiting probe increment path in arctic coordinates. -/
def driftedProbeBrownianPath (r : ℝ) (p : ContinuousPath) : ContinuousPath :=
  Real.sqrt 2 • p + probeLeftDrift r

theorem continuous_driftedProbeBrownianPath (r : ℝ) :
    Continuous (driftedProbeBrownianPath r) :=
  (continuous_const.smul continuous_id).add continuous_const

/-- Law of the `sqrt 2` diffusion with the left drift in the manuscript. -/
def driftedProbeBrownianLaw (r : ℝ) : ProbabilityMeasure ContinuousPath :=
  ⟨twoSidedBrownianMeasure.map (driftedProbeBrownianPath r),
    Measure.isProbabilityMeasure_map (continuous_driftedProbeBrownianPath r).measurable.aemeasurable⟩

/-- Law of that diffusion restricted to the prescribed window. -/
def driftedProbeBrownianWindowLaw (r T : ℝ) : ProbabilityMeasure C(Icc (-T) T, ℝ) :=
  (driftedProbeBrownianLaw r).map
    (ContinuousMap.continuous_restrict (Icc (-T) T)).measurable.aemeasurable

theorem gluedBrownianWindowLaw_eq_drifted (r : ℝ) {T S : ℝ} (hTS : T ≤ S) (hS : 0 < S) :
    gluedBrownianWindowLaw T S (Real.sqrt (2 * S)) (Real.sqrt (2 * S)) 0 (2 * r) =
      driftedProbeBrownianWindowLaw r T := by
  let R : ContinuousPath → C(Icc (-T) T, ℝ) := windowRestriction T
  let F (p : UnitPath × UnitPath) :=
    R (scaledGlueUnitProbePath S (Real.sqrt (2 * S)) (Real.sqrt (2 * S)) 0 (2 * r) p)
  let G (p : UnitPath × UnitPath) := R (Real.sqrt S • glueUnitProbePath S p)
  let D (p : C(Icc (-T) T, ℝ)) := Real.sqrt 2 • p + R (probeLeftDrift r)
  have hR : Continuous R := ContinuousMap.continuous_restrict _
  have hG : Continuous G := hR.comp ((continuous_glueUnitProbePath S).const_smul _)
  have hD : Continuous D := ((continuous_id : Continuous (id : C(Icc (-T) T, ℝ) →
    C(Icc (-T) T, ℝ))).const_smul _).add continuous_const
  have hF : F = D ∘ G := by
    funext p
    unfold F D G
    rw [scaledGlueUnitProbePath_eq, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), ← smul_smul]
    rfl
  have hComm : D ∘ R = R ∘ driftedProbeBrownianPath r := rfl
  apply Subtype.ext
  change (brownianUnitMeasure.prod brownianUnitMeasure).map F =
    (twoSidedBrownianMeasure.map (driftedProbeBrownianPath r)).map R
  rw [hF, ← Measure.map_map hD.measurable hG.measurable,
    ← twoSidedBrownianMeasure_window_eq_unitProduct hTS hS, Measure.map_map hD.measurable hR.measurable,
    Measure.map_map hR.measurable (continuous_driftedProbeBrownianPath r).measurable, hComm]

/-- The actual (6.5) probe interpolation under the exact tilted law. -/
def arcticAnchoredProbePathLaw (P : Parameters) (n : ℕ) {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    ProbabilityMeasure ContinuousPath :=
  anchoredProbePathLaw P.weights u (continuumProbeTilt P n u r)
    (probeVerticalScale P n u) (probeTimeScale P n u) (probeRowCenter P n u)
    (arcticProbeAnchor P n hu) hu (add_pos hu (continuumProbeTilt_pos P n hu hr))

def arcticAnchoredProbeWindowLaw (P : Parameters) (T : ℝ) (n : ℕ)
    {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    ProbabilityMeasure C(Icc (-T) T, ℝ) :=
  (arcticAnchoredProbePathLaw P n hu hr).map
    (ContinuousMap.continuous_restrict (Icc (-T) T)).measurable.aemeasurable

theorem tendsto_arcticAnchoredProbeWindowLaw_of_tilt (P : Parameters) (n : ℕ → ℕ)
    (hN : Tendsto n atTop atTop) (u : ℕ → ℝ) (hu : ∀ j, 0 < u j) {r T v : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) (hv : 0 < v) (hV : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => arcticAnchoredProbeWindowLaw P T (n j) (hu j) hr)
      atTop (𝓝 (driftedProbeBrownianWindowLaw r T)) := by
  let S := T + 1
  have hS : 0 < S := by unfold S; linarith only [hT]
  have hTS : T < S := by unfold S; linarith
  let N (j : ℕ) := n j + 1
  let Q (j : ℕ) := probeVerticalScale P (n j) (u j)
  let H (j : ℕ) := probeTimeScale P (n j) (u j)
  let k (j : ℕ) := continuumProbeTilt P (n j) (u j) r
  let center (j : ℕ) := probeRowCenter P (n j) (u j)
  let a (j : ℕ) : Fin (N j) := arcticProbeAnchor P (n j) (hu j)
  let M (j : ℕ) := anchoredProbeBlockLength (a j) S (H j)
  have hQ₀ (j : ℕ) : 0 < Q j := probeVerticalScale_pos P _ (hu j)
  have hH₀ (j : ℕ) : 0 < H j := probeTimeScale_pos P _ (hu j)
  have hK₀ (j : ℕ) : 0 < u j + k j := add_pos (hu j) (continuumProbeTilt_pos P _ (hu j) hr)
  obtain ⟨hQ, hH, hTiny⟩ := tendsto_probe_scales P n hN u hv hV
  have hTilt : Tendsto (fun j => u j + k j) atTop (𝓝 v) := by
    simpa only [add_zero] using hV.add (tendsto_continuumProbeTilt P (r := r) hQ)
  let K := Icc (v / 2) (v + 1)
  have hPos : K ⊆ Ioi 0 := fun _ hx => (half_pos hv).trans_le hx.1
  have hKn : K ∈ 𝓝 v := Icc_mem_nhds (by linarith only [hv]) (by linarith)
  have hK₁ : ∀ᶠ j in atTop, u j ∈ K := hV hKn
  have hK₂ : ∀ᶠ j in atTop, u j + k j ∈ K := hTilt hKn
  have hKK := hK₁.and hK₂
  have hA := tendsto_arcticProbeAnchor_fraction P n hN u hu hv hV
  have hY := curveHeightAtTilt_mem_unit P hv
  obtain ⟨hM, hM'⟩ := tendsto_anchoredProbeBlockLength a hH₀ hH hTiny hY hA hS
  have hShift := tendsto_arcticProbeAnchor_offset P n u hu hH₀ hH
  have hWin := eventually_anchoredProbeBlock_window a hH₀ hTS hM' hShift
  have hVarR := tendsto_probeBlockScale_div_probeVerticalScale P n M u u hu hu hv hV hV hM'
  have hVarL := tendsto_probeBlockScale_div_probeVerticalScale P n M u (fun j => u j + k j) hu hK₀ hv hV hTilt hM'
  have hDrift := tendsto_probeMeanDrift P n u hu hv hr hV hQ
  have h := tendsto_anchoredProbeWindowLaw_of_scales P.weights (isCompact_Icc (a := v / 2) (b := v + 1)) hPos
    N M a u k Q H center hu hK₀ hKK hQ₀ hH₀
    (fun j => anchoredProbeBlockLength_le_left _ _ _) (fun j => anchoredProbeBlockLength_le_right _ _ _)
    hM hS hWin hM' hVarL hVarR hShift hDrift
  rw [gluedBrownianWindowLaw_eq_drifted r hTS.le hS] at h
  exact h

/-- Fixed-window convergence in Lemma 6.8, for every diverging sequence of
system sizes and every sequence of tilts in a fixed positive compact set. -/
theorem tendsto_arcticAnchoredProbeWindowLaw (P : Parameters) (n : ℕ → ℕ)
    (hN : Tendsto n atTop atTop) (u : ℕ → ℝ) (hu : ∀ j, 0 < u j)
    {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0) (hU : ∀ᶠ j in atTop, u j ∈ K)
    {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) :
    Tendsto (fun j => arcticAnchoredProbeWindowLaw P T (n j) (hu j) hr)
      atTop (𝓝 (driftedProbeBrownianWindowLaw r T)) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hFreq : ∃ᶠ j in atTop, (u ∘ f) j ∈ K := (hf.eventually hU).frequently
  obtain ⟨v, hv, g, hg, hV⟩ := hK.tendsto_subseq' hFreq
  refine ⟨g, ?_⟩
  exact tendsto_arcticAnchoredProbeWindowLaw_of_tilt P (n ∘ f ∘ g)
    (hN.comp (hf.comp hg.tendsto_atTop)) (u ∘ f ∘ g) (fun j => hu (f (g j))) hr hT (hPos hv) hV

/-- The actual inhomogeneous probe has the drifted two-sided Brownian limit
in the topology of uniform convergence on compact intervals. -/
theorem tendsto_arcticAnchoredProbePathLaw (P : Parameters) (n : ℕ → ℕ)
    (hN : Tendsto n atTop atTop) (u : ℕ → ℝ) (hu : ∀ j, 0 < u j)
    {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0) (hU : ∀ᶠ j in atTop, u j ∈ K)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => arcticAnchoredProbePathLaw P (n j) (hu j) hr)
      atTop (𝓝 (driftedProbeBrownianLaw r)) := by
  apply tendsto_continuousPathLaw_of_windows
  intro m
  exact tendsto_arcticAnchoredProbeWindowLaw P n hN u hu hK hPos hU hr (Nat.cast_nonneg m)

end

end SixVertexJams.Probe
