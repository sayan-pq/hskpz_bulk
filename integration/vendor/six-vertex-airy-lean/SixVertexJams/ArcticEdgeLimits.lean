import SixVertexJams.ArcticEnsembleScaling
import SixVertexJams.TopLinePathLaw
import SixVertexJams.ArcticProbeExpectationLimit
import SixVertexJams.BrownianEdgeIdentification

/-!
# Identification of subsequential limits of the actual arctic ensemble
-/

namespace SixVertexJams.LineEnsemble

open MeasureTheory Set Filter Probe WindowLowerTail Spectral Brownian
open scoped ENNReal Topology

noncomputable section

/-- The continuous rescaled multi-line law of the finite six-vertex model. -/
def arcticEnsembleLaw (P : Parameters) (n : ℕ) (u : ℝ) : ProbabilityMeasure Ensemble :=
  ⟨(Configuration.probabilityMeasure P.weights (n + 1)).map (fun σ => arcticEnsemble P σ u),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

def topMarginal (μ : ProbabilityMeasure Ensemble) : ProbabilityMeasure ContinuousPath :=
  μ.map ((measurable_pi_apply 0).aemeasurable)

private theorem eventually_arcticEnsemble_top_eq (P : Parameters) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {u : ℕ → ℝ} {v : ℝ} (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) (T : ℝ) :
    ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ T → ∀ σ : Configuration (N j + 1),
      arcticEnsemble P σ (u j) 0 t = topScaledLine P σ (u j) t := by
  have hPos : ∀ᶠ j in atTop, 0 < u j := hu.eventually_const_lt hv
  filter_upwards [eventually_arcticProbe_inside P hN hv hu T, hPos] with j hj hj₀
  intro t ht σ
  have h := abs_le.mp ht
  have hc := (probeTimeScale_pos P (N j) hj₀).le
  have h₁ := mul_le_mul_of_nonneg_left h.1 hc
  have h₂ := mul_le_mul_of_nonneg_left h.2 hc
  rw [mul_neg] at h₁
  apply arcticEnsemble_top
  · unfold arcticRowTime
    linarith only [h₁, hj.1]
  · unfold arcticRowTime
    linarith only [h₂, hj.2.1]

theorem tendsto_topScaledLineLaw_of_arcticEnsembleLimit (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} {v : ℝ}
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun j => arcticEnsembleLaw P (N j) (u j)) atTop (𝓝 μ)) :
    Tendsto (fun j => topScaledLineLaw P (N j) (u j)) atTop (𝓝 (topMarginal μ)) := by
  apply tendsto_continuousPathLaw_of_windows
  intro T
  let f : ContinuousPath → C(Icc (-(T : ℝ)) T, ℝ) := fun g => g.restrict _
  have hf : Continuous f := ContinuousMap.continuous_restrict _
  have hProj : Continuous (fun L : Ensemble => L 0) := continuous_apply 0
  have hν : Tendsto (fun j => topMarginal (arcticEnsembleLaw P (N j) (u j))) atTop (𝓝 (topMarginal μ)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hProj
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hf
  refine h.congr' ?_
  filter_upwards [eventually_arcticEnsemble_top_eq P hN hv hu T] with j hj
  apply Subtype.ext
  let p := Configuration.probabilityMeasure P.weights (N j + 1)
  let L (σ : Configuration (N j + 1)) := arcticEnsemble P σ (u j)
  let F (σ : Configuration (N j + 1)) := topScaledLinePath P σ (u j)
  let E (L : Ensemble) := L 0
  have hL : Measurable L := measurable_of_countable _
  have hF : Measurable F := measurable_of_countable _
  have hE : Measurable E := measurable_pi_apply 0
  change (((p.map L).map E).map f) = (p.map F).map f
  rw [Measure.map_map hE hL, Measure.map_map hf.measurable (hE.comp hL),
    Measure.map_map hf.measurable hF]
  congr 1
  funext σ
  apply ContinuousMap.ext
  intro t
  exact hj t (abs_le.mpr t.prop) σ

theorem arcticEnsembleLimit_hasTightCenteredTop (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} {v : ℝ}
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun j => arcticEnsembleLaw P (N j) (u j)) atTop (𝓝 μ)) :
    HasTightCenteredTop (μ : Measure Ensemble) := by
  classical
  apply HasTightCenteredTop.of_weak hμ
  let a := v / 2
  let b := v + 1
  have ha : 0 < a := half_pos hv
  have hab : a ≤ b := by dsimp [a, b]; linarith
  obtain ⟨C, hC, c, hc, hBound⟩ := exists_arctic_topScaledLine_pointTail P ha hab
  have hU : ∀ᶠ j in atTop, u j ∈ Icc a b :=
    hu (Icc_mem_nhds (half_lt_self hv) (lt_add_of_pos_right _ zero_lt_one))
  intro ε hε
  let M := max 1 (-Real.log (ε / C) / c)
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hB : C * Real.exp (-c * (M * Real.sqrt M)) ≤ ε := by
    have hS : 1 ≤ Real.sqrt M := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hM
    have hMS : M ≤ M * Real.sqrt M := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hS hM0
    have hlog := (div_le_iff₀ hc).mp (le_max_right (1 : ℝ) (-Real.log (ε / C) / c))
    have he : -c * (M * Real.sqrt M) ≤ Real.log (ε / C) := by
      nlinarith only [hlog, mul_le_mul_of_nonneg_left hMS hc.le]
    calc
      _ ≤ C * Real.exp (Real.log (ε / C)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le
      _ = ε := by rw [Real.exp_log (div_pos hε hC)]; field_simp
  refine ⟨M + 2, fun t => ?_⟩
  obtain ⟨Q₀, _, hTail⟩ := hBound |t| (abs_nonneg t)
  filter_upwards [hU, (tendsto_probeCubeRoot hN).eventually_ge_atTop Q₀,
    eventually_arcticEnsemble_top_eq P hN hv hu |t|] with j hj hLarge hTop
  let G : Set Ensemble := {L | M + 2 < |L 0 t + t ^ 2|}
  have hG : MeasurableSet G :=
    measurableSet_lt measurable_const (((measurable_eval 0 t).add measurable_const).abs)
  let E : Set (Configuration (N j + 1)) := {σ | M + 2 < |topScaledLine P σ (u j) t + t ^ 2|}
  have hPre : (fun σ => arcticEnsemble P σ (u j)) ⁻¹' G = E := by
    ext σ
    simp only [G, E, Set.mem_preimage, Set.mem_setOf_eq, hTop t le_rfl σ]
  change (((Configuration.probabilityMeasure P.weights (N j + 1)).map
    (fun σ => arcticEnsemble P σ (u j))).real G) ≤ _
  rw [Measure.real, Measure.map_apply (measurable_of_countable _) hG, hPre, ← Measure.real,
    Configuration.probabilityMeasure_real_eq_sum]
  simpa only [probabilityOnConfigurations_eq_sum, E, mem_setOf_eq] using
    (hTail (N j) (u j) t M hj le_rfl hM0 hLarge).trans hB

/-- Lemma 6.8 for the top curve of the actual ensemble in (1.13). -/
theorem arcticEnsembleLimit_probe_expectation (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hU : ∀ j, 0 < u j)
    {v r : ℝ} (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) (hr : 0 < r)
    {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun j => arcticEnsembleLaw P (N j) (u j)) atTop (𝓝 μ)) :
    (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f ∂(topMarginal μ : Measure ContinuousPath)) = 1 :=
  lintegral_continuumProbe_eq_one_of_arcticHeightLimit P hN hU hv hu hr
    (tendsto_arcticProbeHeightLaw_of_topScaledLineLaw P hN hU hv hu
      (tendsto_topScaledLineLaw_of_arcticEnsembleLimit P hN hv hu hμ))

/-- Proposition 6.7 for each weak limit whose diffusion-two Brownian
Gibbs property has been established. -/
theorem arcticEnsembleLimit_exists_parabolicAiryShift (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} {v : ℝ}
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun j => arcticEnsembleLaw P (N j) (u j)) atTop (𝓝 μ))
    (hG : HasBrownianGibbs 2 (μ : Measure Ensemble)) :
    ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
      ∃ C : ProbabilityMeasure ℝ, (μ : Measure Ensemble) =
        ((A : Measure Ensemble).prod (C : Measure ℝ)).map parabolicAiryShift :=
  exists_parabolicAiryShift_of_gibbs μ hG (arcticEnsembleLimit_hasTightCenteredTop P hN hv hu hμ)

end

end SixVertexJams.LineEnsemble
