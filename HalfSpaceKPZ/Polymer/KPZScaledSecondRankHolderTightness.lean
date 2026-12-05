module

public import HalfSpaceKPZ.Probability.LocalHolderPathTightness
public import HalfSpaceKPZ.Polymer.KPZScaledDyadicForceCaps

/-! # Compact-open tightness of rank two from a local stochastic Hölder estimate -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The exact compact-open conclusion from probabilistic bounds on all dyadic
chord defects of the actual second curve. -/
theorem isTightMeasureSet_oyLargeDurationSecondRank_of_eventually_unit_holder
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hScale : Tendsto t atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (t n) (ht n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (hHolder : ∀ (a : ℝ) (ε : ℝ≥0∞), 0 < ε →
      ∃ α K : ℝ, 0 < α ∧ 0 ≤ K ∧ ∀ᶠ n in atTop,
        whiteNoiseLaw {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
          K*dist s u^α < dist (oyLargeDurationRankedPaths (G n) ω 1 (a+s))
            (oyLargeDurationRankedPaths (G n) ω 1 (a+u))} ≤ ε) :
    IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω 1)) := by
  let X (n : ℕ) (ω : NoiseTests → ℝ) := oyLargeDurationRankedPaths (G n) ω 1
  have mX (n : ℕ) : Measurable (X n) := (measurable_pi_apply 1).comp
    (measurable_oyLargeDurationRankedPaths (G n))
  let μ n := whiteNoiseLaw.toProbabilityMeasure.map (X n)
  change IsTightMeasureSet (range fun n ↦ (μ n).toMeasure)
  apply isTightMeasureSet_continuousPath_of_eventually_unit_holder μ
  · intro x ε hε
    let L (z : Unit → ℝ × ℝ) := |(z ()).2|
    let Q (n : ℕ) (ω : NoiseTests → ℝ) (_ : Unit) :=
      kpzTopPairAt x (oyLargeDurationRankedPaths (G n) ω)
    have cL : Continuous L := ((continuous_apply ()).snd).abs
    have mQ (n : ℕ) : Measurable (Q n) := Measurable.of_eval fun _ ↦
      (continuous_kpzTopPairAt x).measurable.comp (measurable_oyLargeDurationRankedPaths (G n))
    have hTight : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ |f x|)) := by
      have h := (isTightMeasureSet_oyLargeDurationTopPair_queries (fun _ : Unit ↦ x)
        Z mZ t ht hScale G hG).map cL
      rw [← Set.range_comp'] at h
      change IsTightMeasureSet (range fun n ↦ (whiteNoiseLaw.map (Q n)).map L) at h
      have e (n : ℕ) : (whiteNoiseLaw.map (Q n)).map L = (μ n).toMeasure.map (fun f ↦ |f x|) := by
        change (whiteNoiseLaw.map (Q n)).map L = (whiteNoiseLaw.map (X n)).map (fun f ↦ |f x|)
        rw [Measure.map_map cL.measurable (mQ n),Measure.map_map (continuous_eval_const x).abs.measurable (mX n)]
        rfl
      simpa only [e] using h
    obtain ⟨K,hK,hMass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight ε hε
    obtain ⟨B,hB⟩ := hK.bddAbove
    refine ⟨B,fun n ↦ ?_⟩
    have hSub : {f : C(ℝ,ℝ) | B < |f x|} ⊆ (fun f ↦ |f x|) ⁻¹' Kᶜ :=
      fun f hf h ↦ hf.not_ge (hB h)
    refine (measure_mono hSub).trans ?_
    rw [← Measure.map_apply (continuous_eval_const x).abs.measurable hK.measurableSet.compl]
    exact hMass _ (mem_range_self n)
  · intro a ε hε
    obtain ⟨α,K,hα,hK,h⟩ := hHolder a ε hε
    refine ⟨α,K,hα,hK,?_⟩
    let B : Set C(ℝ,ℝ) := {f | ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
      K*dist s u^α < dist (f (a+s)) (f (a+u))}
    have mB : MeasurableSet B := by
      have hB : B = ⋃ s : Icc (0:ℝ) 1, ⋃ u : Icc (0:ℝ) 1,
          {f : C(ℝ,ℝ) | K*dist (s:ℝ) (u:ℝ)^α < dist (f (a+s)) (f (a+u))} := by
        ext f
        simp only [B,mem_ofPred_eq,mem_iUnion,Subtype.exists,exists_prop]
      rw [hB]
      apply IsOpen.measurableSet
      apply isOpen_iUnion
      intro s
      apply isOpen_iUnion
      intro u
      exact isOpen_lt continuous_const ((continuous_eval_const _).dist (continuous_eval_const _))
    filter_upwards [h] with n hn
    change (whiteNoiseLaw.map (X n)) B ≤ ε
    rw [Measure.map_apply (mX n) mB]
    exact hn

end HalfSpaceKPZ.Polymer
