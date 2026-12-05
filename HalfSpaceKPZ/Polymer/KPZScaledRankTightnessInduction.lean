module

public import HalfSpaceKPZ.Polymer.KPZScaledRankUpperTail
public import HalfSpaceKPZ.Polymer.KPZScaledBottomRankTightness
public import HalfSpaceKPZ.Polymer.KPZScaledNextRankActualLower
import HalfSpaceKPZ.Polymer.KPZActualSoftGibbs

/-! # Lower-tail induction for full ranked compact-open tightness -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem tightSequence_of_eventually_compact_sets {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (hSingle : ∀ n, IsTightMeasureSet {μ n})
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ n in atTop, μ n Kᶜ ≤ ε) :
    IsTightMeasureSet (range μ) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K,hK,hTail⟩ := h ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTail
  choose A hA hTailA using fun i : Fin N ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hSingle i.val) ε hε
  refine ⟨K ∪ ⋃ i, A i,hK.union (isCompact_iUnion hA),?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hN n hn)
  · let i : Fin N := ⟨n,lt_of_not_ge hn⟩
    exact (measure_mono (compl_subset_compl.mpr ((subset_iUnion A i).trans subset_union_right))).trans
      (hTailA i _ (mem_singleton _))

set_option maxHeartbeats 800000 in
/-- Exact induction in rank: a lower one-point bound for the next line in
terms of compact tightness of the preceding lines suffices for tightness
of the entire scaled ranked path law. -/
theorem isTightMeasureSet_oyLargeDurationRankedPaths_of_nextLowerTail
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hScale : Tendsto t atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (t n) (ht n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (hLower : ∀ m : ℕ,
      (∀ j ≤ m, IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map
        (fun ω ↦ oyLargeDurationRankedPaths (G n) ω j))) →
      ∀ (x : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ B : ℝ, ∀ᶠ n in atTop,
        whiteNoiseLaw {ω | oyLargeDurationRankedPaths (G n) ω (m+1) x < B} ≤ ε) :
    IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))) := by
  let P (n : ℕ) := oyLargeDurationRankedPaths (G n)
  let μ (n : ℕ) := whiteNoiseLaw.toProbabilityMeasure.map (P n)
  let c (n : ℕ) := (landscapeSHEInverseTemperature (t n)).toNNReal
  have hc : ∀ᶠ n in atTop, 1 ≤ c n := by
    have h : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop := by
      simpa only [c,Function.comp_def,Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (ht _)).le] using
        tendsto_landscapeSHEInverseTemperature.comp hScale
    exact h.eventually_ge_atTop 1
  have mP (n : ℕ) : Measurable (P n) := measurable_oyLargeDurationRankedPaths (G n)
  have hGibbs (n j : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
      let E := oySpatialTopBlockPrefixExterior j 0 a T
      let I := oySpatialTopBlockWindow j a T
      (μ n).toMeasure.map (fun p ↦ (E p,I p)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel j 0 a hT (c n)) :=
    oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n) (hG n) j 0 a T hT
  have hCompact (m : ℕ) : ∀ j ≤ m, IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (fun ω ↦ P n ω j)) := by
    induction m with
    | zero =>
      intro j hj
      have h : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact isTightMeasureSet_oyLargeDurationRankedPaths_top Z mZ t ht hScale G
    | succ m hm =>
      have hPoint (j : Fin (m+1)) (x : ℝ) : IsTightMeasureSet
          (range fun n ↦ whiteNoiseLaw.map (fun ω ↦ P n ω j.val x)) := by
        have h := (hm j.val (Nat.le_of_lt_succ j.isLt)).map (continuous_eval_const x)
        rw [← Set.range_comp'] at h
        have e (n : ℕ) : (whiteNoiseLaw.map (fun ω ↦ P n ω j.val)).map (fun f ↦ f x) =
            whiteNoiseLaw.map (fun ω ↦ P n ω j.val x) :=
          Measure.map_map (ContinuousMap.measurable_eval x) ((measurable_pi_apply j.val).comp (mP n))
        simpa only [e] using h
      have hNew (x : ℝ) : IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (fun ω ↦ P n ω (m+1) x)) := by
        let F (n : ℕ) (ω : NoiseTests → ℝ) := P n ω (m+1) x
        have mF (n : ℕ) : Measurable (F n) := (ContinuousMap.measurable_eval x).comp
          ((measurable_pi_apply (m+1)).comp (mP n))
        apply tightSequence_of_eventually_compact_sets (fun n ↦ whiteNoiseLaw.map (F n))
        · intro n
          let _ : IsProbabilityMeasure (whiteNoiseLaw.map (F n)) :=
            (Measure.isProbabilityMeasure_map_iff (mF n).aemeasurable).2 inferInstance
          exact isTightMeasureSet_singleton
        · intro ε hε
          let η := ε/2
          have hη : 0 < η := ENNReal.div_pos hε.ne' (by norm_num)
          have hηSum : η+η = ε := by
            rw [← two_mul,mul_comm]
            exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
          obtain ⟨B,hB,hUpper⟩ := exists_eventually_oyLargeDurationNextRank_upperTail
            t ht hScale G hG m hPoint x η hη
          obtain ⟨A,hLower'⟩ := hLower m hm x η hη
          refine ⟨Icc A B,isCompact_Icc,?_⟩
          filter_upwards [hLower',hUpper] with n hLow hUp
          rw [Measure.map_apply (mF n) isClosed_Icc.measurableSet.compl]
          have hSub : F n ⁻¹' (Icc A B)ᶜ ⊆ {ω | F n ω < A} ∪ {ω | B < F n ω} := by
            intro ω hω
            exact not_and_or.mp hω |>.elim (Or.inl ∘ lt_of_not_ge) (Or.inr ∘ lt_of_not_ge)
          exact (measure_mono hSub).trans ((measure_union_le ..).trans ((add_le_add hLow hUp).trans_eq hηSum))
      have hThrough (j : Fin (m+1+1)) (x : ℝ) : IsTightMeasureSet
          (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p j.val x)) := by
        have e (n : ℕ) : (μ n).toMeasure.map (fun p ↦ p j.val x) =
            whiteNoiseLaw.map (fun ω ↦ P n ω j.val x) :=
          Measure.map_map ((ContinuousMap.measurable_eval x).comp (measurable_pi_apply j.val)) (mP n)
        simp_rw [e]
        by_cases hj : j.val < m+1
        · exact hPoint ⟨j.val,hj⟩ x
        · have he : j.val = m+1 := le_antisymm (Nat.le_of_lt_succ j.isLt) (le_of_not_gt hj)
          simpa only [he] using hNew x
      have hNewPath := isTightMeasureSet_kpzScaledBottomRank_of_pointLaws μ m c hc hThrough hGibbs
      have hRank : IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (fun ω ↦ P n ω (m+1))) := by
        have e (n : ℕ) : (μ n).toMeasure.map (fun p ↦ p (m+1)) =
            whiteNoiseLaw.map (fun ω ↦ P n ω (m+1)) :=
          Measure.map_map (measurable_pi_apply _) (mP n)
        simpa only [e] using hNewPath
      intro j hj
      exact (Nat.le_succ_iff.mp hj).elim (hm j) (fun e ↦ e.symm ▸ hRank)
  change IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (P n))
  refine isTightMeasureSet_pi_of_coordinate (fun n ↦ whiteNoiseLaw.map (P n)) ?_
  intro j
  have e : (fun n ↦ (whiteNoiseLaw.map (P n)).map (fun p ↦ p j)) =
      (fun n ↦ whiteNoiseLaw.map (fun ω ↦ P n ω j)) :=
    funext fun n ↦ Measure.map_map (measurable_pi_apply j) (mP n)
  rw [e]
  exact hCompact j j le_rfl

/-- Compact-open tightness of the actual whole countable scaled KPZ ensemble,
obtained by iterating the lower-tail induction. -/
theorem isTightMeasureSet_oyLargeDurationRankedPaths
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hScale : Tendsto t atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (t n) (ht n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths)) :
    IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))) := by
  apply isTightMeasureSet_oyLargeDurationRankedPaths_of_nextLowerTail Z mZ t ht hScale G hG
  intro m hPrev x ε hε
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hηFin : η ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hηPos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηFin
  let P (n : ℕ) := oyLargeDurationRankedPaths (G n)
  let μ (n : ℕ) := oyLargeDurationRankedProbabilityLaw (G n)
  have mP (n : ℕ) : Measurable (P n) := measurable_oyLargeDurationRankedPaths (G n)
  have hPrev' (j : Fin (m+1)) : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p j.val)) := by
    have e (n : ℕ) : (μ n).toMeasure.map (fun p ↦ p j.val) = whiteNoiseLaw.map (fun ω ↦ P n ω j.val) :=
      Measure.map_map (measurable_pi_apply j.val) (mP n)
    simpa only [e] using hPrev j.val (Nat.le_of_lt_succ j.isLt)
  obtain ⟨B,hB⟩ := exists_eventually_oyLargeDurationRankedPaths_next_compactFloor t ht hScale G hG m hPrev'
    x x le_rfl hηPos
  refine ⟨B,?_⟩
  filter_upwards [hB] with n hn
  let S : Set (ℕ → C(ℝ,ℝ)) := {p | p (m+1) x < B}
  have mS : MeasurableSet S := measurableSet_lt
    ((ContinuousMap.measurable_eval x).comp (measurable_pi_apply (m+1))) measurable_const
  have hS : S ⊆ {p | ∃ y ∈ Icc x x, p (m+1) y < B} :=
    fun p hp ↦ ⟨x,⟨le_rfl,le_rfl⟩,hp⟩
  have h := (measure_mono (μ := (μ n).toMeasure) hS).trans hn
  change (whiteNoiseLaw.map (P n)) S ≤ _ at h
  rw [Measure.map_apply (mP n) mS,ENNReal.ofReal_toReal hηFin] at h
  exact h.trans (min_le_left _ _)

/-- Compact-open tightness of the full scaled KPZ line ensemble along
every diverging sequence of durations. -/
theorem isTightMeasureSet_oyLargeDurationRankedProbabilityLaws
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n)) :
    IsTightMeasureSet (range fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure) := by
  obtain ⟨Z,mZ,_,_⟩ := nonempty_continuousSHEVersion_full.some.exists_jointlyMeasurable
  exact isTightMeasureSet_oyLargeDurationRankedPaths Z mZ τ hτ hScale G
    (fun n ↦ oyGaussianRankedPathVersion_topBlockSoftGibbs (G n))

end HalfSpaceKPZ.Polymer
