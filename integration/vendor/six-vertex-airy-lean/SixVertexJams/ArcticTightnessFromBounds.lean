import SixVertexJams.ArcticEdgeLimits
import SixVertexJams.ArcticHeightInduction
import SixVertexJams.ContinuousPathTightness
import SixVertexJams.PathModulusTightness
import SixVertexJams.EnsembleGapLimit

namespace SixVertexJams.WindowLowerTail

open Set Filter MeasureTheory Spectral Brownian Probe LineEnsemble
open scoped Topology ENNReal

noncomputable section

private theorem isOpen_modulusBad_real {X : Type*} [MetricSpace X] [CompactSpace X]
    (δ ρ : ℝ) : IsOpen (modulusBad (X := X) δ ρ) := by
  let S := {p : X × X | dist p.1 p.2 < δ}
  have he : modulusBad (X := X) δ ρ =
      ⋃ p : S, {f : C(X, ℝ) | ρ < dist (f p.val.1) (f p.val.2)} := by
    ext f
    simp only [modulusBad, mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨s, t, h, ht⟩ => ⟨⟨⟨s, t⟩, h⟩, ht⟩,
      fun ⟨p, h⟩ => ⟨p.val.1, p.val.2, p.property, h⟩⟩
  rw [he]
  exact isOpen_iUnion fun p => isOpen_lt continuous_const
    ((continuous_eval_const (x := p.val.1)).dist (continuous_eval_const (x := p.val.2)))

theorem arcticEnsembleLaw_real_apply (P : Parameters) (n : ℕ) (u : ℝ)
    (E : Set Ensemble) (hE : MeasurableSet E) :
    (arcticEnsembleLaw P n u : Measure Ensemble).real E =
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) => arcticEnsemble P σ u ∈ E) := by
  classical
  change ((Configuration.probabilityMeasure P.weights (n + 1)).map
    (fun σ => arcticEnsemble P σ u)).real E = _
  rw [Measure.real, Measure.map_apply (measurable_of_countable _) hE]
  change (Configuration.probabilityMeasure P.weights (n + 1)).real _ = _
  rw [Configuration.probabilityMeasure_real_eq_sum, probabilityOnConfigurations_eq_sum]
  rfl

set_option maxHeartbeats 1800000 in
/-- Compact height and oscillation bounds stated in finite model probabilities
give tightness of the actual full ensemble laws. -/
theorem isTight_arcticEnsembleLaw_of_height_modulus (P : Parameters) {u₀ u₁ : ℝ}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ}
    (hu : ∀ᶠ i in atTop, u i ∈ Icc u₀ u₁)
    (hHeight : ∀ j : ℕ, ArcticRankHeightTight P u₀ u₁ j)
    (hMod : ∀ (j T : ℕ) (ε ρ : ℝ), 0 < ε → 0 < ρ → ∃ δ > 0,
      ∀ᶠ i in atTop, probabilityOnConfigurations P.weights (fun σ : Configuration (N i + 1) =>
        windowRestriction (T : ℝ) (arcticEnsemble P σ (u i) j) ∈ modulusBad δ ρ) ≤ ε) :
    IsTightMeasureSet (range fun i => (arcticEnsembleLaw P (N i) (u i) : Measure Ensemble)) := by
  classical
  apply isTightMeasureSet_arcticEnsemble_of_rank
  intro j
  let e : Ensemble → ContinuousPath := fun L => L j
  have he : Measurable e := measurable_pi_apply j
  let μ (i : ℕ) := (arcticEnsembleLaw P (N i) (u i)).map he.aemeasurable
  change IsTightMeasureSet (range fun i => (μ i : Measure ContinuousPath))
  apply isTightMeasureSet_continuousPath_of_windows
  intro T
  let X := Icc (-(T : ℝ)) (T : ℝ)
  letI : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : ContinuousPath → C(X, ℝ) := windowRestriction (T : ℝ)
  have hf : Measurable f := (ContinuousMap.continuous_restrict _).measurable
  let g (i : ℕ) (σ : Configuration (N i + 1)) := f (arcticEnsemble P σ (u i) j)
  let ν (i : ℕ) := (μ i).map hf.aemeasurable
  let A (i : ℕ) : Finset C(X, ℝ) := Finset.univ.image (g i)
  have heq (i : ℕ) : (ν i : Measure C(X, ℝ)) =
      (Configuration.probabilityMeasure P.weights (N i + 1)).map (g i) := by
    change (((Configuration.probabilityMeasure P.weights (N i + 1)).map
      (fun σ => arcticEnsemble P σ (u i))).map e).map f = _
    rw [Measure.map_map he (measurable_of_countable _), Measure.map_map hf (he.comp (measurable_of_countable _))]
    rfl
  have hSupport (i : ℕ) : ∀ᵐ f' ∂(ν i : Measure C(X, ℝ)), f' ∈ A i := by
    rw [heq]
    apply (ae_map_iff (measurable_of_countable _).aemeasurable ((A i).finite_toSet.measurableSet)).mpr
    exact Eventually.of_forall fun σ => Finset.mem_image_of_mem _ (Finset.mem_univ σ)
  have hReal (i : ℕ) (G : Set C(X, ℝ)) (hG : MeasurableSet G) :
      (ν i : Measure C(X, ℝ)).real G =
        probabilityOnConfigurations P.weights (fun σ : Configuration (N i + 1) => g i σ ∈ G) := by
    rw [heq, Measure.real, Measure.map_apply (measurable_of_countable _) hG]
    change (Configuration.probabilityMeasure P.weights (N i + 1)).real _ = _
    rw [Configuration.probabilityMeasure_real_eq_sum, probabilityOnConfigurations_eq_sum]
    rfl
  have hConvert (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ r > (0 : ℝ), ∀ (i : ℕ) (G : Set C(X, ℝ)), (ν i : Measure C(X, ℝ)).real G ≤ r →
        (ν i : Measure C(X, ℝ)) G ≤ ε := by
    let e₀ := min ε 1
    have he₀ : 0 < e₀ := lt_min hε zero_lt_one
    have hetop : e₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨e₀.toReal, ENNReal.toReal_pos he₀.ne' hetop, fun i G h => ?_⟩
    haveI : IsProbabilityMeasure (ν i : Measure C(X, ℝ)) := (ν i).prop
    exact ((ENNReal.ofReal_toReal (measure_ne_top (ν i : Measure C(X, ℝ)) G)).symm.le.trans
      (ENNReal.ofReal_le_ofReal h)).trans ((ENNReal.ofReal_toReal hetop).le.trans (min_le_left _ _))
  change IsTightMeasureSet (range fun i => (ν i : Measure C(X, ℝ)))
  apply isTightMeasureSet_of_eventual_modulus A hSupport
  · intro ε hε
    obtain ⟨r, hr, hR⟩ := hConvert ε hε
    obtain ⟨M, hM, hBound⟩ := hHeight j (T : ℝ) (Nat.cast_nonneg T) r hr
    refine ⟨M, hM.le, ?_⟩
    filter_upwards [hN.eventually hBound, hu] with i hi hu'
    apply hR
    rw [hReal i _ (isOpen_lt continuous_const continuous_norm).measurableSet]
    refine ((probabilityOnConfigurations_mono P.weights ?_).trans_lt (hi (u i) hu')).le
    intro σ hσ
    have hb : ¬∀ t : X, ‖g i σ t‖ ≤ M := fun h =>
      (not_le_of_gt hσ) ((ContinuousMap.norm_le (g i σ) hM.le).mpr h)
    push_neg at hb
    obtain ⟨t, ht⟩ := hb
    exact ⟨(t : ℝ), abs_le.mpr t.property, by simpa only [Real.norm_eq_abs] using ht⟩
  · intro ε ρ hε hρ
    obtain ⟨r, hr, hR⟩ := hConvert ε hε
    obtain ⟨δ, hδ, hBound⟩ := hMod j T r ρ hr hρ
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hBound] with i hi
    apply hR
    rw [hReal i _ (isOpen_modulusBad_real δ ρ).measurableSet]
    exact hi

/-- Finite-domain gap bounds supply strict ordering of every weak limit. -/
theorem arcticEnsembleLimit_strictlyOrdered_of_gap_bounds (P : Parameters)
    {N : ℕ → ℕ} {u : ℕ → ℝ} {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun i => arcticEnsembleLaw P (N i) (u i)) atTop (𝓝 μ))
    (hGap : ∀ (j T : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ᶠ i in atTop,
      probabilityOnConfigurations P.weights (fun σ : Configuration (N i + 1) =>
        arcticEnsemble P σ (u i) ∈ smallAdjacentGap j T δ) ≤ ε) :
    ∀ᵐ L ∂(μ : Measure Ensemble), StrictlyOrdered L := by
  apply strictlyOrdered_of_smallAdjacentGap_probability hμ
  intro j T ε hε
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hrN : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨δ, hδ, hBound⟩ := hGap j T r.toReal (ENNReal.toReal_pos hr.ne' hrN)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hBound] with i hi
  let ν := arcticEnsembleLaw P (N i) (u i)
  haveI : IsProbabilityMeasure (ν : Measure Ensemble) := ν.prop
  have hReal := arcticEnsembleLaw_real_apply P (N i) (u i) (smallAdjacentGap j T δ)
    (isOpen_smallAdjacentGap j T δ).measurableSet
  have hP := ENNReal.ofReal_le_ofReal (hReal.trans_le hi)
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (ν : Measure Ensemble) _),
    ENNReal.ofReal_toReal hrN] at hP
  exact hP.trans (min_le_left _ _)

end

end SixVertexJams.WindowLowerTail
