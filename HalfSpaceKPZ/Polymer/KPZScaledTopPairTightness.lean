module

public import HalfSpaceKPZ.Polymer.KPZScaledSecondRankLower
public import HalfSpaceKPZ.Polymer.KPZScaledSecondRankUpper
public import HalfSpaceKPZ.Polymer.KPZScaledTopPairOrder
public import HalfSpaceKPZ.Polymer.CompactOpenChartLawTightness

/-! # Tightness of the actual top pair at finitely many spatial points -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 600000

private theorem tightSequence_of_eventually_compact {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : ℕ → Measure α) (hSingle : ∀ n, IsTightMeasureSet {μ n})
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set α, IsCompact K ∧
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

/-- The top two evaluations at the origin form a tight family for the
actual large-duration ranked profiles. -/
theorem isTightMeasureSet_oyLargeDurationTopPair_origin
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (T n) (hT n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths)) :
    IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (fun ω ↦
      (oyLargeDurationRankedPaths (G n) ω 0 0,oyLargeDurationRankedPaths (G n) ω 1 0))) := by
  let Q (n : ℕ) (ω : NoiseTests → ℝ) := (oyLargeDurationRankedPaths (G n) ω 0 0,oyLargeDurationRankedPaths (G n) ω 1 0)
  let μ n := whiteNoiseLaw.map (Q n)
  let X (n : ℕ) (ω : NoiseTests → ℝ) := oyLargeDurationRankedPaths (G n) ω 0
  let Y (n : ℕ) (ω : NoiseTests → ℝ) := oyLargeDurationRankedPaths (G n) ω 1 0
  let E (f : C(ℝ,ℝ)) := f 0
  have cE : Continuous E := continuous_eval_const _
  have mX (n : ℕ) : Measurable (X n) := (measurable_pi_apply 0).comp (measurable_oyLargeDurationRankedPaths (G n))
  have mY (n : ℕ) : Measurable (Y n) := (ContinuousMap.measurable_eval _).comp
    ((measurable_pi_apply 1).comp (measurable_oyLargeDurationRankedPaths (G n)))
  have mQ (n : ℕ) : Measurable (Q n) := (cE.measurable.comp (mX n)).prodMk (mY n)
  have hX (n : ℕ) : (μ n).map Prod.fst = (whiteNoiseLaw.map (X n)).map E := by
    unfold μ
    rw [Measure.map_map measurable_fst (mQ n),Measure.map_map cE.measurable (mX n)]
    rfl
  have hY (n : ℕ) : (μ n).map Prod.snd = whiteNoiseLaw.map (Y n) := by
    unfold μ
    exact Measure.map_map measurable_snd (mQ n)
  change IsTightMeasureSet (range μ)
  apply IsTightMeasureSet.prodMk
  · rw [← Set.range_comp]
    simp_rw [Function.comp_def,Measure.fst,hX]
    rw [Set.range_comp']
    exact (isTightMeasureSet_oyLargeDurationRankedPaths_top Z mZ T hT hScale G).map cE
  · rw [← Set.range_comp]
    simp_rw [Function.comp_def,Measure.snd,hY]
    apply tightSequence_of_eventually_compact
      (hSingle := fun n ↦ by
        let _ : IsProbabilityMeasure (whiteNoiseLaw.map (Y n)) :=
          (Measure.isProbabilityMeasure_map_iff (mY n).aemeasurable).2 inferInstance
        exact isTightMeasureSet_singleton)
    intro ε hε
    by_cases hFin : ε = ⊤
    · subst ε
      exact ⟨∅,isCompact_empty,Eventually.of_forall fun _ ↦ le_top⟩
    let d := ε.toReal/2
    have hd : 0 < d := half_pos (ENNReal.toReal_pos hε.ne' hFin)
    obtain ⟨a,ha⟩ := exists_eventually_oyLargeDurationRankedPaths_second_lowerTail Z mZ T hT hScale G hG hd
    obtain ⟨b,hb⟩ := exists_eventually_oyLargeDurationRankedPaths_second_upperTail Z mZ T hT hScale G hG hd
    refine ⟨Icc a b,isCompact_Icc,?_⟩
    filter_upwards [ha,hb] with n hn hn'
    rw [Measure.map_apply (mY n) measurableSet_Icc.compl]
    have hs : (Y n) ⁻¹' (Icc a b)ᶜ ⊆ {ω | Y n ω < a} ∪ {ω | b ≤ Y n ω} := by
      intro ω h
      change ¬ (a ≤ Y n ω ∧ Y n ω ≤ b) at h
      exact (not_and_or.mp h).elim (fun h ↦ Or.inl (lt_of_not_ge h)) (fun h ↦ Or.inr (le_of_not_ge h))
    refine (measure_mono hs).trans ((measure_union_le ..).trans ((add_le_add hn hn').trans_eq ?_))
    rw [← ENNReal.ofReal_add hd.le hd.le,show d+d = ε.toReal by unfold d; ring,ENNReal.ofReal_toReal hFin]

/-- Parabolic spatial stationarity transfers actual top-pair tightness to
any deterministic spatial point. -/
theorem isTightMeasureSet_oyLargeDurationTopPair_at
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (T n) (hT n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths)) (x : ℝ) :
    IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (fun ω ↦
      (oyLargeDurationRankedPaths (G n) ω 0 x,oyLargeDurationRankedPaths (G n) ω 1 x))) := by
  let Q (n : ℕ) (y : ℝ) := kpzTopPairAt y ∘ oyLargeDurationRankedPaths (G n)
  let D (p : ℝ × ℝ) := (p.1-x^2,p.2-x^2)
  have cD : Continuous D := by unfold D; fun_prop
  have mQ (n : ℕ) (y : ℝ) : Measurable (Q n y) :=
    (continuous_kpzTopPairAt y).measurable.comp (measurable_oyLargeDurationRankedPaths (G n))
  have hEq (n : ℕ) : whiteNoiseLaw.map (Q n x) = (whiteNoiseLaw.map (Q n 0)).map D := by
    have mR (a : ℝ) : Measurable (oyLargeDurationRestoredRankedPaths (G n) a) :=
      Measurable.of_eval fun m ↦ ContinuousMap.measurable_iff_eval.mpr fun y ↦
        ((ContinuousMap.measurable_eval (y+a)).comp
          ((measurable_pi_apply m).comp (measurable_oyLargeDurationRankedPaths (G n)))).add_const _
    have h := congrArg (fun μ : Measure _ ↦ μ.map (D ∘ kpzTopPairAt 0))
      (map_oyLargeDurationRestoredRankedPaths_spatial_shift (G n) x)
    have mE := cD.measurable.comp (continuous_kpzTopPairAt 0).measurable
    rw [Measure.map_map mE (mR x),Measure.map_map mE (mR 0)] at h
    rw [Measure.map_map cD.measurable (mQ n 0)]
    have hL : (D ∘ kpzTopPairAt 0) ∘ oyLargeDurationRestoredRankedPaths (G n) x = Q n x := by
      funext ω
      change (oyLargeDurationRankedPaths (G n) ω 0 (0+x)+(0+x)^2-x^2,
        oyLargeDurationRankedPaths (G n) ω 1 (0+x)+(0+x)^2-x^2) = _
      simp only [zero_add,add_sub_cancel_right]
      rfl
    have hR : (D ∘ kpzTopPairAt 0) ∘ oyLargeDurationRestoredRankedPaths (G n) 0 = D ∘ Q n 0 := by
      funext ω
      change (oyLargeDurationRankedPaths (G n) ω 0 (0+0)+(0+0)^2-x^2,
        oyLargeDurationRankedPaths (G n) ω 1 (0+0)+(0+0)^2-x^2) = _
      norm_num
      rfl
    simpa only [hL,hR] using h
  change IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (Q n x))
  simp_rw [hEq]
  rw [Set.range_comp']
  exact (isTightMeasureSet_oyLargeDurationTopPair_origin Z mZ T hT hScale G hG).map cD

/-- The actual top pair is tight jointly at any finite family of spatial
locations, or in the product topology on a countable family. -/
theorem isTightMeasureSet_oyLargeDurationTopPair_queries
    {I : Type*} [Countable I] (x : I → ℝ)
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (T n) (hT n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths)) :
    IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (fun ω i ↦
      (oyLargeDurationRankedPaths (G n) ω 0 (x i),oyLargeDurationRankedPaths (G n) ω 1 (x i)))) := by
  let Q (n : ℕ) (ω : NoiseTests → ℝ) (i : I) := kpzTopPairAt (x i) (oyLargeDurationRankedPaths (G n) ω)
  have mQ (n : ℕ) : Measurable (Q n) := Measurable.of_eval fun i ↦
    (continuous_kpzTopPairAt (x i)).measurable.comp (measurable_oyLargeDurationRankedPaths (G n))
  apply isTightMeasureSet_pi_of_coordinate (fun n ↦ whiteNoiseLaw.map (Q n))
  intro i
  have h (n : ℕ) : (whiteNoiseLaw.map (Q n)).map (fun f ↦ f i) =
      whiteNoiseLaw.map (fun ω ↦ (oyLargeDurationRankedPaths (G n) ω 0 (x i),oyLargeDurationRankedPaths (G n) ω 1 (x i))) :=
    Measure.map_map (measurable_pi_apply i) (mQ n)
  simp_rw [h]
  exact isTightMeasureSet_oyLargeDurationTopPair_at Z mZ T hT hScale G hG (x i)

/-- Any countable set of fixed spatial queries admits a subsequence of
the actual top-pair evaluations with strictly ordered limiting values. -/
theorem exists_oyLargeDurationTopPair_query_limit
    {I : Type*} [Countable I] (x : I → ℝ)
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (T n) (hT n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths)) :
    ∃ (u : ℕ → ℕ) (ν : ProbabilityMeasure (I → ℝ × ℝ)), StrictMono u ∧
      Tendsto (fun n ↦ whiteNoiseLaw.toProbabilityMeasure.map (fun ω i ↦
        (oyLargeDurationRankedPaths (G (u n)) ω 0 (x i),oyLargeDurationRankedPaths (G (u n)) ω 1 (x i))))
        atTop (𝓝 ν) ∧ ∀ᵐ p ∂ν.toMeasure, ∀ i, (p i).2 < (p i).1 := by
  let Q (n : ℕ) (ω : NoiseTests → ℝ) (i : I) := kpzTopPairAt (x i) (oyLargeDurationRankedPaths (G n) ω)
  let μ (n : ℕ) := whiteNoiseLaw.toProbabilityMeasure.map (Q n)
  have mQ (n : ℕ) : Measurable (Q n) := Measurable.of_eval fun i ↦
    (continuous_kpzTopPairAt (x i)).measurable.comp (measurable_oyLargeDurationRankedPaths (G n))
  have hTight := isTightMeasureSet_oyLargeDurationTopPair_queries x Z mZ T hT hScale G hG
  have hC : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight using 1
    ext ρ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨μ n,mem_range_self n,rfl⟩
  obtain ⟨ν,_,u,hu,hν⟩ := hC.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨u,ν,hu,hν,ae_all_iff.mpr fun i ↦ ?_⟩
  let E (p : I → ℝ × ℝ) := p i
  have cE : Continuous E := continuous_apply i
  have hP (n : ℕ) : (μ n).map E = whiteNoiseLaw.toProbabilityMeasure.map
      (fun ω ↦ kpzTopPairAt (x i) (oyLargeDurationRankedPaths (G n) ω)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map cE.measurable (mQ n)
  have hLim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (μ ∘ u) ν hν cE
  simp_rw [Function.comp_apply,hP] at hLim
  have hOrder := ae_strict_oyLargeDurationTopPair_limit Z mZ (T ∘ u) (fun n ↦ hT (u n))
    (hScale.comp hu.tendsto_atTop) (fun n ↦ G (u n)) (fun n ↦ hG (u n)) (x i) (ν.map E) hLim
  exact ae_of_ae_map cE.measurable.aemeasurable hOrder

end HalfSpaceKPZ.Polymer
