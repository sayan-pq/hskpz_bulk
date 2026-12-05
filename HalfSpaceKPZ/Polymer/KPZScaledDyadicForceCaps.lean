module

public import HalfSpaceKPZ.Polymer.KPZScaledTentForceMoment

/-! # Uniformly probable exterior caps from finite top-pair queries -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Finite top-pair tightness controls both the scalar top cap and the
common-mode top-two cap on each macroscopic window. -/
theorem exists_oyLargeDurationTentForceCaps_compl_le
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hScale : Tendsto t atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (t n) (ht n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (a : ℝ) (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, whiteNoiseLaw {ω | oyLargeDurationRankedPaths (G n) ω ∉
        kpzScaledTentForceCap 0 a T M (fun z ↦ z 0) ∩
          kpzScaledTentForceCap 1 a T M (fun z ↦ (z 0+z 1)/2)} ≤ ε := by
  let x : Fin 3 → ℝ := ![a,a+((T/2:ℝ≥0):ℝ),a+(T:ℝ)]
  let Q (n : ℕ) (ω : NoiseTests → ℝ) (i : Fin 3) := kpzTopPairAt (x i) (oyLargeDurationRankedPaths (G n) ω)
  let B (u : ℝ × ℝ) : ℝ := max |u.1| |(u.1+u.2)/2|
  let R (u : Fin 3 → ℝ × ℝ) := max (B (u 0)) (max (B (u 1)) (B (u 2)))
  have cB : Continuous B := by unfold B; fun_prop
  have cR : Continuous R := by
    unfold R
    exact (cB.comp (continuous_apply 0)).max ((cB.comp (continuous_apply 1)).max (cB.comp (continuous_apply 2)))
  have mQ (n : ℕ) : Measurable (Q n) := Measurable.of_eval fun i ↦
    (continuous_kpzTopPairAt (x i)).measurable.comp (measurable_oyLargeDurationRankedPaths (G n))
  have hTight : IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (R ∘ Q n)) := by
    have h := (isTightMeasureSet_oyLargeDurationTopPair_queries x Z mZ t ht hScale G hG).map cR
    rw [← Set.range_comp'] at h
    change IsTightMeasureSet (range fun n ↦ (whiteNoiseLaw.map (Q n)).map R) at h
    have e (n : ℕ) : (whiteNoiseLaw.map (Q n)).map R = whiteNoiseLaw.map (R ∘ Q n) :=
      Measure.map_map cR.measurable (mQ n)
    simpa only [e] using h
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight ε hε
  obtain ⟨C,hC⟩ := hK.bddAbove
  let M := max 0 C
  refine ⟨M,le_max_left _ _,fun n ↦ ?_⟩
  have hSub : {ω | oyLargeDurationRankedPaths (G n) ω ∉
        kpzScaledTentForceCap 0 a T M (fun z ↦ z 0) ∩
          kpzScaledTentForceCap 1 a T M (fun z ↦ (z 0+z 1)/2)} ⊆ (R ∘ Q n) ⁻¹' Kᶜ := by
    intro ω hω h
    have hR : R (Q n ω) ≤ M := (hC (show R (Q n ω) ∈ K from h)).trans (le_max_right _ _)
    have hB (i : Fin 3) : B (Q n ω i) ≤ M := by
      apply le_trans _ hR
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact hω ⟨⟨(le_max_left _ _).trans (hB 0),(le_max_left _ _).trans (hB 1),
      (le_max_left _ _).trans (hB 2)⟩,
      ⟨(le_max_right _ _).trans (hB 0),(le_max_right _ _).trans (hB 1),
        (le_max_right _ _).trans (hB 2)⟩⟩
  refine (measure_mono hSub).trans ?_
  rw [← Measure.map_apply (cR.measurable.comp (mQ n)) hK.measurableSet.compl]
  exact hTail _ (mem_range_self n)

/-- Endpoint tightness bounds the unit-window chord of the actual second curve. -/
theorem exists_oyLargeDurationSecondRank_unit_chordTail_le
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hScale : Tendsto t atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (t n) (ht n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (a : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, whiteNoiseLaw {ω | M <
      dist (oyLargeDurationRankedPaths (G n) ω 1 (a+1)) (oyLargeDurationRankedPaths (G n) ω 1 a)} ≤ ε := by
  let x : Fin 2 → ℝ := ![a,a+1]
  let Q (n : ℕ) (ω : NoiseTests → ℝ) (i : Fin 2) := kpzTopPairAt (x i) (oyLargeDurationRankedPaths (G n) ω)
  let R (z : Fin 2 → ℝ × ℝ) := dist (z 1).2 (z 0).2
  have cR : Continuous R := ((continuous_apply 1).snd).dist ((continuous_apply 0).snd)
  have mQ (n : ℕ) : Measurable (Q n) := Measurable.of_eval fun i ↦
    (continuous_kpzTopPairAt (x i)).measurable.comp (measurable_oyLargeDurationRankedPaths (G n))
  have hTight : IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (R ∘ Q n)) := by
    have h := (isTightMeasureSet_oyLargeDurationTopPair_queries x Z mZ t ht hScale G hG).map cR
    rw [← Set.range_comp'] at h
    change IsTightMeasureSet (range fun n ↦ (whiteNoiseLaw.map (Q n)).map R) at h
    have e (n : ℕ) : (whiteNoiseLaw.map (Q n)).map R = whiteNoiseLaw.map (R ∘ Q n) :=
      Measure.map_map cR.measurable (mQ n)
    simpa only [e] using h
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight ε hε
  obtain ⟨B,hB⟩ := hK.bddAbove
  let M := max 0 B
  refine ⟨M,le_max_left _ _,fun n ↦ ?_⟩
  have hSub : {ω | M < dist (oyLargeDurationRankedPaths (G n) ω 1 (a+1))
      (oyLargeDurationRankedPaths (G n) ω 1 a)} ⊆ (R ∘ Q n) ⁻¹' Kᶜ := by
    intro ω hω h
    change M < R (Q n ω) at hω
    exact hω.not_ge ((hB h).trans (le_max_right _ _))
  refine (measure_mono hSub).trans ?_
  rw [← Measure.map_apply (cR.measurable.comp (mQ n)) hK.measurableSet.compl]
  exact hTail _ (mem_range_self n)

end HalfSpaceKPZ.Polymer
