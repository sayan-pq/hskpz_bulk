import SixVertexJams.JointProbeMoments
import SixVertexJams.ProbeWindowComparison
import SixVertexJams.ContinuumProbeWindow
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Expectations of the weak continuum limit on compact windows
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Spectral
open scoped Topology ENNReal

noncomputable section

theorem continuous_pathWindowMaximum {T : ℝ} (hT : 0 ≤ T) :
    Continuous (fun z : ContinuousPath × ContinuousPath => pathWindowMaximum T z.1 z.2) := by
  let I := Icc (-T) T
  letI : Nonempty I := ⟨⟨0, by constructor <;> linarith⟩⟩
  let F (z : ContinuousPath × ContinuousPath) := (z.1 - z.2).restrict I
  have hF : Continuous F := (ContinuousMap.continuous_restrict I).comp (continuous_fst.sub continuous_snd)
  exact lipschitzWith_compactSup.continuous.comp hF

/-- Compact-window exponential with the finite or limiting log-normalization. -/
def pathWindowExp (r T : ℝ) (z : ℝ × (ContinuousPath × ContinuousPath)) : ℝ :=
  Real.exp (z.1 + r * pathWindowMaximum T z.2.1 z.2.2)

theorem continuous_pathWindowExp (r : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (pathWindowExp r T) :=
  Real.continuous_exp.comp (continuous_fst.add
    (continuous_const.mul ((continuous_pathWindowMaximum hT).comp continuous_snd)))

theorem normalizedProbeIntegrand_eq_grid (P : Parameters) {n : ℕ} {u k Q H r : ℝ}
    (hQ : 0 < Q) (hH : H ≠ 0) (hkQ : k * Q = r) (center : ℝ)
    (a : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hS : S.Nonempty)
    (σ : Configuration (n + 1)) (x : Fin (n + 1) → ℕ) :
    normalizedProbeIntegrand P u k a S hS σ x =
      Real.exp (probeNormalizationExponent P n u k a.val +
        r * probeGridMaximum H center (probeHeightPath P σ u Q H center)
          (anchoredProbePath P.weights u Q H center a x) S hS) := by
  let Q₀ := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
  have hQ₀ : 0 < Q₀ := by dsimp [Q₀]; positivity
  have hMax : probeGridMaximum H center (probeHeightPath P σ u Q H center)
      (anchoredProbePath P.weights u Q H center a x) S hS =
      probeScaledMaximum P u Q σ a S hS x := by
    unfold probeGridMaximum
    simp_rw [probeHeightPath_grid _ _ _ _ hH, probeGridTime,
      anchoredProbePath_grid _ hH, probeScaledMaximum_eq_sup P u hQ]
  have hScale : k * Q₀ * probeScaledMaximum P u Q₀ σ a S hS x =
      k * Q * probeScaledMaximum P u Q σ a S hS x := by
    unfold probeScaledMaximum
    field_simp
  rw [hMax, ← hkQ]
  change Real.exp (probeNormalizationExponent P n u k a.val +
    k * Q₀ * probeScaledMaximum P u Q₀ σ a S hS x) = _
  rw [hScale]

/-- The expected compact exponential passes to the limit when both path
laws and the deterministic log-normalization converge. -/
theorem tendsto_integral_pathWindowExp (r : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {μs νs : ℕ → ProbabilityMeasure ContinuousPath} {μ ν : ProbabilityMeasure ContinuousPath}
    {es : ℕ → ℝ} {e : ℝ} (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (he : Tendsto es atTop (𝓝 e)) {M : ℝ} (hM : 0 ≤ M)
    (hSq : ∀ᶠ n in atTop, (∫⁻ z, ENNReal.ofReal (pathWindowExp r T (es n, z) ^ 2)
      ∂(μs n : Measure ContinuousPath).prod (νs n)) ≤ ENNReal.ofReal M) :
    Integrable (fun z => pathWindowExp r T (e, z)) ((μ : Measure ContinuousPath).prod ν) ∧
    Tendsto (fun n => ∫ z, pathWindowExp r T (es n, z)
      ∂(μs n : Measure ContinuousPath).prod (νs n)) atTop
      (𝓝 (∫ z, pathWindowExp r T (e, z) ∂(μ : Measure ContinuousPath).prod ν)) := by
  have hp : Tendsto (fun n => (μs n).prod (νs n)) atTop (𝓝 (μ.prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds hν)
  have hDir : Tendsto (fun n => diracProba (es n)) atTop (𝓝 (diracProba e)) :=
    continuous_diracProba.continuousAt.tendsto.comp he
  have hJoint : Tendsto (fun n => (diracProba (es n)).prod ((μs n).prod (νs n))) atTop
      (𝓝 ((diracProba e).prod (μ.prod ν))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hDir.prodMk_nhds hp)
  have hF := continuous_pathWindowExp r hT
  have hSq' : ∀ᶠ n in atTop, (∫⁻ z, ENNReal.ofReal (pathWindowExp r T z ^ 2)
      ∂(↑((diracProba (es n)).prod ((μs n).prod (νs n))) :
        Measure (ℝ × (ContinuousPath × ContinuousPath)))) ≤ ENNReal.ofReal M := by
    filter_upwards [hSq] with n hn
    change (∫⁻ z, ENNReal.ofReal (pathWindowExp r T z ^ 2)
      ∂(Measure.dirac (es n)).prod ((μs n : Measure ContinuousPath).prod (νs n))) ≤ _
    have hMeas : Measurable (fun z => ENNReal.ofReal (pathWindowExp r T z ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hF.pow 2).measurable
    rw [Measure.dirac_prod, lintegral_map hMeas measurable_prodMk_left]
    exact hn
  have hW := tendsto_integral_of_weak_of_secondMoment hJoint hF (fun _ => Real.exp_nonneg _) hM hSq'
  have hSqLim := lintegral_weakLimit_le hJoint (hF.pow 2) (fun z => sq_nonneg (pathWindowExp r T z)) hM hSq'
  have hI := integrable_of_lintegral_sq_lt_top hF.measurable (fun _ => Real.exp_nonneg _)
    (hSqLim.trans_lt ENNReal.ofReal_lt_top)
  change Integrable (pathWindowExp r T) (Measure.dirac e |>.prod ((μ : Measure ContinuousPath).prod ν)) at hI
  rw [Measure.dirac_prod] at hI
  refine ⟨hI.comp_measurable measurable_prodMk_left, ?_⟩
  have hInt (a : ℝ) (p q : ProbabilityMeasure ContinuousPath) :
      (∫ z, pathWindowExp r T z
        ∂(↑((diracProba a).prod (p.prod q)) : Measure (ℝ × (ContinuousPath × ContinuousPath)))) =
      (∫ z, pathWindowExp r T (a, z) ∂(p : Measure ContinuousPath).prod q) := by
    change (∫ z, pathWindowExp r T z ∂(Measure.dirac a).prod ((p : Measure ContinuousPath).prod q)) = _
    rw [Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable
      hF.measurable.aestronglyMeasurable]
  simpa only [hInt] using hW

end

end SixVertexJams.Probe
