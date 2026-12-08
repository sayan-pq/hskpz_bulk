import SixVertexJams.ArcticEnsembleTightness
import SixVertexJams.GeometricAiryBrownianLimit
import SixVertexJams.ArcticCornerEnsemble
import SixVertexJams.PaperArcticEnsemble
import SixVertexJams.ArcticFluctuationTails

/-!
# The Airy line ensemble at the arctic edge

The Airy–Brownian variational limit and the geometric Rains identity
evaluate the probe expectation of the stationary Airy ensemble. This
identifies the limit for every admissible six-vertex regime.
-/

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory Spectral Probe WindowLowerTail Brownian
open scoped Topology ENNReal

noncomputable section

/-- The stationary Airy law has the probe identity (6.6) from the
Airy–Brownian variational formula and the geometric Rains identity. -/
theorem exists_AiryLaw_with_probe_identity :
    ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
      ∀ r > 0, (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
        ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) = 1 := by
  obtain ⟨A,hA⟩ := Airy.exists_stationaryAiryLaw
  have hq : 0 < (1/2 : ℝ) := by norm_num
  have h₁ : (1/2 : ℝ) < 1 := by norm_num
  exact ⟨A,hA,fun _ hr => GeometricLPP.lintegral_stationaryAiryProbe_eq_one hA hq h₁ hr⟩

/-- The unique stationary Airy law specified by the extended Airy kernel. -/
def _root_.SixVertexJams.Airy.stationaryAiryLaw : ProbabilityMeasure Ensemble :=
  Classical.choose exists_AiryLaw_with_probe_identity

theorem _root_.SixVertexJams.Airy.isStationaryAiryLaw_stationaryAiryLaw :
    Airy.IsStationaryAiryLaw (Airy.stationaryAiryLaw : Measure Ensemble) :=
  (Classical.choose_spec exists_AiryLaw_with_probe_identity).1

/-- Equation (6.6) for the actual stationary Airy law. -/
theorem lintegral_stationaryAiryProbe_eq_one {r : ℝ} (hr : 0 < r) :
    (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
      ∂((Airy.stationaryAiryLaw : Measure Ensemble).map
        (fun L : Ensemble => L 0 - parabolaPath))) = 1 :=
  (Classical.choose_spec exists_AiryLaw_with_probe_identity).2 r hr

/-- Theorem 1.3 in the south-east path coordinates, for any compact
set of positive tilts and any deterministic sequence in that set. -/
theorem tendsto_arcticEnsemble (P : Parameters) (u : ℕ → ℝ) {I : Set ℝ}
    (hI : IsCompact I) (hPos : I ⊆ Ioi 0) (hU : ∀ n, u n ∈ I) :
    Tendsto (fun n => arcticEnsembleLaw P n (u n)) atTop
      (𝓝 (Airy.stationaryAiryLaw.map measurable_parabolicAiry.aemeasurable)) := by
  obtain ⟨a, ha, hMin⟩ := hI.exists_isMinOn ⟨u 0, hU 0⟩ continuousOn_id
  obtain ⟨b, hb, hMax⟩ := hI.exists_isMaxOn ⟨u 0, hU 0⟩ continuousOn_id
  have hBox (n : ℕ) : u n ∈ Icc a b := ⟨hMin (hU n), hMax (hU n)⟩
  have ha' : 0 < a := hPos ha
  apply tendsto_arcticEnsemble_of_gibbs_and_probe_expectation P u hI hPos hU
    (arcticEnsembleLaw_isTight_compact_tilts P ha' (hMax ha) tendsto_id hBox) _
    Airy.stationaryAiryLaw Airy.isStationaryAiryLaw_stationaryAiryLaw
  · intro r hr
    apply lintegral_stationaryAiryProbe_eq_one
    simp only [mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> norm_num
  · intro N hN μ hμ
    exact (arcticEnsembleLimit_ordered_Gibbs_compact_tilts P ha' hN
      (fun j => hBox (N j)) hμ).2

/-- Theorem 1.3 after any of the four corner reflections. -/
theorem _root_.SixVertexJams.ArcticCorner.tendsto_ensembleLaw
    (corner : ArcticCorner) (P : Parameters) (u : ℕ → ℝ) {I : Set ℝ}
    (hI : IsCompact I) (hPos : I ⊆ Ioi 0) (hU : ∀ n, u n ∈ I) :
    Tendsto (fun n => corner.ensembleLaw P n (u n)) atTop
      (𝓝 (Airy.stationaryAiryLaw.map measurable_parabolicAiry.aemeasurable)) := by
  exact (tendsto_arcticEnsemble (corner.parameters P) u hI hPos hU).congr
    (fun n => (corner.ensembleLaw_eq_oriented P n (u n)).symm)

/-- Theorem 1.3 in the manuscript's exact finite path convention. -/
theorem _root_.SixVertexJams.ArcticCorner.tendsto_paperEnsembleLaw
    (corner : ArcticCorner) (P : Parameters) (u : ℕ → ℝ) {I : Set ℝ}
    (hI : IsCompact I) (hPos : I ⊆ Ioi 0) (hU : ∀ n, u n ∈ I) :
    Tendsto (fun n => corner.paperEnsembleLaw P n (u n)) atTop
      (𝓝 (Airy.stationaryAiryLaw.map measurable_parabolicAiry.aemeasurable)) :=
  corner.tendsto_paperEnsembleLaw_of_ensembleLaw P tendsto_id hI hPos hU
    (corner.tendsto_ensembleLaw P u hI hPos hU)

/-- The top Airy value at the origin, with GUE Tracy–Widom distribution. -/
def tracyWidomGUELaw : ProbabilityMeasure ℝ :=
  Airy.stationaryAiryLaw.map (measurable_eval 0 0).aemeasurable

theorem tracyWidomGUELaw_cdf (s : ℝ) :
    (tracyWidomGUELaw : Measure ℝ).real (Iic s) = Airy.tracyWidomGUECDF s :=
  topAtZero_CDF_eq_tracyWidom Airy.stationaryAiryLaw Airy.isStationaryAiryLaw_stationaryAiryLaw s

/-- The one-point convergence in Corollary 1.4 with the inverse arctic tilt
at the sampled row and the prescribed tangent scaling. The compact arc
condition only needs to hold for sufficiently large squares. -/
theorem tendsto_normalizedArcticRowLaw_tracyWidom (P : Parameters) (s : ℕ → ℕ)
    {I : Set ℝ} (hI : IsCompact I) (hArc : I ⊆ arcticHeightRange P)
    (hRows : ∀ᶠ n in atTop, (s n : ℝ) / (n + 1 : ℝ) ∈ I) :
    Tendsto (fun n => normalizedArcticRowLaw P n
      (curveTiltAtHeight P ((s n : ℝ) / (n + 1 : ℝ))) (s n)) atTop (𝓝 tracyWidomGUELaw) := by
  let y (n : ℕ) := (s n : ℝ) / (n + 1 : ℝ)
  let u (n : ℕ) := curveTiltAtHeight P (y n)
  classical
  have hY : ∀ᶠ n in atTop, y n ∈ arcticHeightRange P :=
    hRows.mono fun _ h => hArc h
  have hU : ∀ᶠ n in atTop, 0 < u n :=
    hY.mono fun _ h => curveTiltAtHeight_pos P h
  have hE : ∀ᶠ n in atTop, curveHeightAtTilt P (u n) = y n :=
    hY.mono fun _ h => curveHeightAtTilt_curveTiltAtHeight P h
  have hS : ∀ᶠ n in atTop, s n ≤ n + 1 := by
    filter_upwards [hY] with n hn
    have h₀ : (n + 1 : ℝ) > 0 := by positivity
    have hy := hn.2.trans_le
      (sub_le_self 1 (lowerEndpointAbscissa_pos_lt_one P).1.le)
    exact_mod_cast ((div_le_one h₀).mp hy.le)
  let J := curveTiltAtHeight P '' I
  have hJ : IsCompact J := hI.image_of_continuousOn ((continuousOn_curveTiltAtHeight P).mono hArc)
  have hJpos : J ⊆ Ioi 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact curveTiltAtHeight_pos P (hArc hz)
  have hJU : ∀ᶠ n in atTop, u n ∈ J := hRows.mono fun n hn => ⟨y n, hn, rfl⟩
  obtain ⟨n₀, hn₀⟩ := hJU.exists
  let w (n : ℕ) := if u n ∈ J then u n else u n₀
  have hw (n : ℕ) : w n ∈ J := by
    by_cases h : u n ∈ J
    · simpa only [w, if_pos h] using h
    · simpa only [w, if_neg h] using hn₀
  have hL := tendsto_arcticEnsemble P w hJ hJpos hw
  have hEq : (fun n => arcticEnsembleLaw P n (w n)) =ᶠ[atTop]
      (fun n => arcticEnsembleLaw P n (u n)) := hJU.mono fun n hn => by simp only [w, if_pos hn]
  exact tendsto_normalizedArcticRowLaw_of_ensemble P u s hU hS hE
    Airy.stationaryAiryLaw (hL.congr' hEq)

end

end SixVertexJams.LineEnsemble
