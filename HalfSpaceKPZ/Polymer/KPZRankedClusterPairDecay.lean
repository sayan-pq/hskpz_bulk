module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterMarginals
public import HalfSpaceKPZ.Polymer.FullSpaceDivergingPairLimit
public import HalfSpaceKPZ.Polymer.AiryTopLineEmpirical

/-! # Long-distance self-decorrelation of every ranked KPZ cluster limit -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem tendsto_atTop_of_moving_diagonals {X : Type*} [TopologicalSpace X] [RegularSpace X]
    (F : ℕ → ℝ → X) (G : ℝ → X) (z : X)
    (hFixed : ∀ y, Tendsto (fun n ↦ F n y) atTop (𝓝 (G y)))
    (hMoving : ∀ (n : ℕ → ℕ) (y : ℕ → ℝ), Tendsto n atTop atTop →
      (∀ i, 0 < y i) → Tendsto y atTop atTop →
      Tendsto (fun i ↦ F (n i) (y i)) atTop (𝓝 z)) :
    Tendsto G atTop (𝓝 z) := by
  by_contra hNo
  obtain ⟨U,hU,hBad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hNo
  obtain ⟨V,hV,hClosed,hVU⟩ := exists_mem_nhds_isClosed_subset hU
  have hBadAt (i : ℕ) : ∃ y : ℝ, (i:ℝ)+1 ≤ y ∧ G y ∉ U :=
    ((eventually_ge_atTop ((i:ℝ)+1)).and_frequently hBad).exists
  choose y hy hGy using hBadAt
  have hyPos (i : ℕ) : 0 < y i := (by positivity : (0:ℝ) < (i:ℝ)+1).trans_le (hy i)
  have hyLim : Tendsto y atTop atTop := tendsto_atTop_mono hy
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hnAt (i : ℕ) : ∃ n : ℕ, i ≤ n ∧ F n (y i) ∉ V := by
    have hNot : G (y i) ∈ Vᶜ := fun h ↦ hGy i (hVU h)
    exact ((eventually_ge_atTop i).and ((hFixed (y i)).eventually
      (hClosed.isOpen_compl.mem_nhds hNot))).exists
  choose n hn hFn using hnAt
  have hnLim : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hNear : ∀ᶠ i in atTop, F (n i) (y i) ∈ V := (hMoving n y hnLim hyPos hyLim).eventually hV
  obtain ⟨i,hi⟩ := hNear.exists
  exact hFn i hi

/-- Read two restored heights of the top curve of a ranked profile. -/
@[expose] def kpzRankedRestoredTopPair (a b : ℝ) (f : ℕ → C(ℝ,ℝ)) : ℝ × ℝ :=
  (f 0 a+a^2,f 0 b+b^2)

private theorem continuous_kpzRankedRestoredTopPair (a b : ℝ) :
    Continuous (kpzRankedRestoredTopPair a b) :=
  (((continuous_eval_const a).comp (continuous_apply 0)).add continuous_const).prodMk
    (((continuous_eval_const b).comp (continuous_apply 0)).add continuous_const)

/-- In any ranked KPZ cluster limit, two restored top heights become
independent Tracy–Widom variables at diverging spatial separation. -/
theorem tendsto_map_oyLargeDurationRankedProbabilityLaw_cluster_top_pair_atTop
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    Tendsto (fun y ↦ μ.map (kpzRankedRestoredTopPair 0 y)) atTop
      (𝓝 (gueTracyWidomMeasure.prod gueTracyWidomMeasure).toProbabilityMeasure) := by
  apply tendsto_atTop_of_moving_diagonals
    (fun n y ↦ (oyLargeDurationRankedProbabilityLaw (G n)).map (kpzRankedRestoredTopPair 0 y))
  · intro y
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ
      (continuous_kpzRankedRestoredTopPair 0 y)
  · intro n y hn hy hY
    have hActual := tendstoInDistribution_fullSHEParabolicHeight_pair_of_divergingTarget F mF hLaw
      (τ ∘ n) y (fun i ↦ hτ (n i)) hy (hScale.comp hn) hY
    have hWeak := hActual.tendsto
    have hId : ((gueTracyWidomMeasure.prod gueTracyWidomMeasure).map id).toProbabilityMeasure =
        (gueTracyWidomMeasure.prod gueTracyWidomMeasure).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [hId] at hWeak
    apply hWeak.congr
    intro i
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    let P := oyLargeDurationRankedPaths (G (n i))
    change _ = (whiteNoiseLaw.map P).map (kpzRankedRestoredTopPair 0 (y i))
    rw [Measure.map_map (continuous_kpzRankedRestoredTopPair 0 _).measurable
      (measurable_oyLargeDurationRankedPaths _)]
    apply Measure.map_congr
    filter_upwards [ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight (G (n i)) F] with w hw
    change _ = (P w 0 0+0^2,P w 0 (y i)+(y i)^2)
    rw [hw 0,hw (y i)]
    simp [fullSHEParabolicHeightAfterCut,narrowWedgeStartCutEndpoint,landscapeParabolicSHEHeight,
      landscapeParabolicCost,Function.comp_apply]

private theorem map_oyLargeDurationRankedProbabilityLaw_cluster_top_pair_shift
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (a b : ℝ) :
    μ.map (kpzRankedRestoredTopPair a b) = μ.map (kpzRankedRestoredTopPair 0 (b-a)) := by
  let E (f : ℕ → C(ℝ,ℝ)) : ℝ × ℝ := (f 0 0,f 0 (b-a))
  have mE : Measurable E :=
    ((ContinuousMap.measurable_eval (0:ℝ)).comp (measurable_pi_apply (0:ℕ))).prodMk
      ((ContinuousMap.measurable_eval (b-a)).comp (measurable_pi_apply (0:ℕ)))
  have h := congrArg (fun ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) ↦ ν.toMeasure.map E)
    (map_oyLargeDurationRankedProbabilityLaw_cluster_spatial_shift τ hτ G hμ a)
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map mE (continuous_kpzRestoredRankedPathShift a).measurable,
    Measure.map_map mE (continuous_kpzRestoredRankedPathShift 0).measurable] at h
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  convert h using 2
  · funext f
    simp [E,kpzRankedRestoredTopPair,kpzRestoredRankedPathShift,Function.comp_apply]
  · funext f
    simp [E,kpzRankedRestoredTopPair,kpzRestoredRankedPathShift,Function.comp_apply]

private theorem tendsto_kpzRankedRestoredTopPair_thresholds_atTop
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (h : Tendsto (fun y ↦ μ.map (kpzRankedRestoredTopPair 0 y)) atTop
      (𝓝 (gueTracyWidomMeasure.prod gueTracyWidomMeasure).toProbabilityMeasure)) (b c : ℝ) :
    Tendsto (fun y ↦ (μ.map (kpzRankedRestoredTopPair 0 y)).toMeasure.real (Iic b ×ˢ Iic c))
      atTop (𝓝 (cdf gueTracyWidomMeasure b * cdf gueTracyWidomMeasure c)) := by
  have hNull (a : ℝ) : gueTracyWidomMeasure (frontier (Iic a)) = 0 :=
    measure_mono_null (frontier_Iic_subset a) (gueTracyWidomMeasure_singleton a)
  let A := Iic b ×ˢ Iic c
  have hBoundary : (gueTracyWidomMeasure.prod gueTracyWidomMeasure) (frontier A) = 0 := by
    rw [show frontier A = closure (Iic b) ×ˢ frontier (Iic c) ∪
      frontier (Iic b) ×ˢ closure (Iic c) from frontier_prod_eq _ _]
    apply measure_union_null
    · rw [Measure.prod_prod,hNull,mul_zero]
    · rw [Measure.prod_prod,hNull,zero_mul]
  have hM := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hBoundary
  have hReal := (ENNReal.tendsto_toReal (measure_ne_top (gueTracyWidomMeasure.prod gueTracyWidomMeasure) A)).comp hM
  rw [cdf_eq_real,cdf_eq_real]
  simpa only [A,Function.comp_def,Measure.real,Measure.prod_prod,ENNReal.toReal_mul] using hReal

/-- The empirical height CDF of every stationary restored ranked KPZ cluster
converges in mean square to the GUE Tracy–Widom CDF. -/
theorem tendsto_oyLargeDurationRankedProbabilityLaw_cluster_top_empirical_meanSquare
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) (b : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ f, ((∑ j ∈ Finset.range n,
      (airyTopLineBelowIndicator b j f-cdf gueTracyWidomMeasure b))/(n:ℝ))^2
      ∂(μ.toMeasure.map stationaryTopLineOfParabolicEnsemble)) atTop (𝓝 0) := by
  let R := stationaryTopLineOfParabolicEnsemble
  let ν := μ.toMeasure.map R
  have mR : Measurable R := Measurable.of_eval fun t ↦
    ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply (0:ℕ))).add_const (t^2)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).mpr inferInstance
  let S (y : ℝ) := (μ.map (kpzRankedRestoredTopPair 0 y)).toMeasure.real (Iic b ×ˢ Iic b)
  have hPair := tendsto_map_oyLargeDurationRankedProbabilityLaw_cluster_top_pair_atTop F mF hLaw τ hτ hScale G hμ
  refine tendsto_topLineEmpiricalCDF_meanSquare_of_pairDecay ν b (cdf gueTracyWidomMeasure b)
    (cdf_nonneg _ _) (cdf_le_one _ _) S ?_ ?_
    (by simpa only [S,pow_two] using tendsto_kpzRankedRestoredTopPair_thresholds_atTop hPair b b)
  · intro j
    let E (f : ℝ → ℝ) := f (j:ℝ)
    let A (f : ℕ → C(ℝ,ℝ)) := f 0 (j:ℝ)
    let B (p : ℝ) := p+(j:ℝ)^2
    have hA := map_oyLargeDurationRankedProbabilityLaw_cluster_top_onePoint F mF τ hτ hScale G hμ (j:ℝ)
    have mA : Measurable A :=
      (ContinuousMap.measurable_eval (j:ℝ)).comp (measurable_pi_apply (0:ℕ))
    have mB : Measurable B := measurable_id.add_const ((j:ℝ)^2)
    have hOne : ν.map E = gueTracyWidomMeasure := by
      rw [Measure.map_map (measurable_pi_apply _) mR,show E ∘ R = B ∘ A from rfl,← Measure.map_map mB mA]
      change (μ.toMeasure.map (fun p ↦ p 0 (j:ℝ))).map B = _
      have mSub : Measurable (fun v : ℝ ↦ v-(j:ℝ)^2) := measurable_id.sub_const _
      rw [hA,Measure.map_map mB mSub]
      have he : B ∘ (fun v ↦ v-(j:ℝ)^2) = id := by funext v; simp [B]
      rw [he,Measure.map_id]
    rw [cdf_eq_real,Measure.real,Measure.real,← hOne,Measure.map_apply (measurable_pi_apply _) measurableSet_Iic]
    rfl
  · intro i j _
    let E (f : ℝ → ℝ) : ℝ × ℝ := (f (i:ℝ),f (j:ℝ))
    have mE : Measurable E := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hTwo : ν.map E = (μ.map (kpzRankedRestoredTopPair 0 ((j:ℝ)-i))).toMeasure := by
      rw [Measure.map_map mE mR,show E ∘ R = kpzRankedRestoredTopPair i j from rfl,
        ← ProbabilityMeasure.toMeasure_map,
        map_oyLargeDurationRankedProbabilityLaw_cluster_top_pair_shift τ hτ G hμ]
    unfold S Measure.real
    rw [← hTwo,Measure.map_apply mE (measurableSet_Iic.prod measurableSet_Iic)]
    rfl

end HalfSpaceKPZ.Polymer
