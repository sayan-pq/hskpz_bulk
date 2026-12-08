import SixVertexJams.ArcticEdgeLimits
import SixVertexJams.TightProbabilityLaws
import SixVertexJams.AiryUniqueness

/-!
# Identification and subsequence argument for the arctic edge

The inputs here are tightness and the Brownian Gibbs property of
subsequential limits from Proposition 6.5, and the Airy expectation (6.6).
-/

namespace SixVertexJams.LineEnsemble

open MeasureTheory Filter Set Probe Spectral Brownian
open scoped ENNReal Topology

noncomputable section

theorem arcticEnsembleLimit_eq_parabolicAiry_of_probe_expectation (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hU : ∀ j, 0 < u j) {v : ℝ}
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun j => arcticEnsembleLaw P (N j) (u j)) atTop (𝓝 μ))
    (hG : HasBrownianGibbs 2 (μ : Measure Ensemble))
    (A : ProbabilityMeasure Ensemble) (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hMoment : ∀ r ∈ ({1, 2} : Set ℝ),
      (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
        ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) = 1) :
    μ = A.map measurable_parabolicAiry.aemeasurable := by
  obtain ⟨A', hA', C, hShift⟩ := arcticEnsembleLimit_exists_parabolicAiryShift P hN hv hu hμ hG
  have he := Airy.stationaryAiryLaw_unique hA' hA
  rw [he] at hShift
  apply Subtype.ext
  exact eq_parabolicAiry_of_probe_expectations twoSidedBrownianMeasure μ A C hShift hMoment fun r hr => by
    have hR : 0 < r := by
      simp only [mem_insert_iff, mem_singleton_iff] at hr
      rcases hr with rfl | rfl <;> norm_num
    exact arcticEnsembleLimit_probe_expectation P hN hU hv hu hR hμ

/-- Tightness and the Gibbs and Airy moment identities imply convergence of
the entire sequence, including for varying tilts in a positive compact set. -/
theorem tendsto_arcticEnsemble_of_gibbs_and_probe_expectation (P : Parameters)
    (u : ℕ → ℝ) {J : Set ℝ} (hJ : IsCompact J) (hPos : J ⊆ Ioi 0) (hU : ∀ n, u n ∈ J)
    (hTight : IsTightMeasureSet (range fun n => (arcticEnsembleLaw P n (u n) : Measure Ensemble)))
    (hGibbs : ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ μ : ProbabilityMeasure Ensemble,
      Tendsto (fun j => arcticEnsembleLaw P (N j) (u (N j))) atTop (𝓝 μ) →
      HasBrownianGibbs 2 (μ : Measure Ensemble))
    (A : ProbabilityMeasure Ensemble) (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hMoment : ∀ r ∈ ({1, 2} : Set ℝ),
      (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
        ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) = 1) :
    Tendsto (fun n => arcticEnsembleLaw P n (u n)) atTop (𝓝 (A.map measurable_parabolicAiry.aemeasurable)) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hT : IsTightMeasureSet (range fun n => (arcticEnsembleLaw P (f n) (u (f n)) : Measure Ensemble)) :=
    hTight.subset (by rintro _ ⟨n, rfl⟩; exact mem_range_self (f n))
  obtain ⟨μ, a, ha, hμ⟩ := exists_weakSubsequence_of_tight (fun n => arcticEnsembleLaw P (f n) (u (f n))) hT
  obtain ⟨v, hv, b, hb, hV⟩ := hJ.tendsto_subseq (x := u ∘ f ∘ a) (fun n => hU (f (a n)))
  let N := f ∘ a ∘ b
  have hN : Tendsto N atTop atTop := hf.comp (ha.tendsto_atTop.comp hb.tendsto_atTop)
  have hML : Tendsto (fun n => arcticEnsembleLaw P (N n) (u (N n))) atTop (𝓝 μ) :=
    hμ.comp hb.tendsto_atTop
  have hEq := arcticEnsembleLimit_eq_parabolicAiry_of_probe_expectation P hN
    (fun n => hPos (hU (N n))) (hPos hv) hV hML (hGibbs N hN μ hML) A hA hMoment
  refine ⟨a ∘ b, ?_⟩
  rw [← hEq]
  exact hML

end

end SixVertexJams.LineEnsemble
