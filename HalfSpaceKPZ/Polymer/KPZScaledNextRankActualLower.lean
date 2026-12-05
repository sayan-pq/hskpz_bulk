module

public import HalfSpaceKPZ.Polymer.KPZScaledNextRankLower
public import HalfSpaceKPZ.Polymer.KPZRankedSubsequentialIdentification
import HalfSpaceKPZ.Polymer.KPZRankedSoftGibbsDilation
import HalfSpaceKPZ.Polymer.CompactOpenChartLawTightness

/-! # The next-line lower envelope for actual large-duration KPZ laws -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

private theorem continuous_kpzScaledPrefixParabolicMean (m : ℕ) (x : ℝ) :
    Continuous (fun f : Paths ↦ kpzScaledPrefixParabolicMean m f x) := by
  unfold kpzScaledPrefixParabolicMean gaussianVectorMean
  fun_prop

/-- A finite compactly tight prefix has a uniform height cap on each fixed window. -/
theorem exists_kpzScaledPrefix_heightCap_of_tight
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ)
    (h : ∀ i : Fin (m+1), IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ f i.val)))
    (a b : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, (μ n).toMeasure
      {f | ∃ (i : Fin (m+1)) (x : ℝ), x ∈ Icc a b ∧ B < |f i.val x|} ≤ ε := by
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : LocallyCompactSpace (Icc a b) := isClosed_Icc.locallyCompactSpace
  let R (f : C(ℝ,ℝ)) := f.restrict (Icc a b)
  let F (f : Paths) (i : Fin (m+1)) := R (f i.val)
  have cR : Continuous R := ContinuousMap.continuous_precomp
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))
  have cF : Continuous F := continuous_pi fun i ↦ cR.comp (continuous_apply i.val)
  have hF : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map F) := by
    apply isTightMeasureSet_pi_of_coordinate
    intro i
    have hRi := (h i).map cR
    rw [← Set.range_comp'] at hRi
    have hMap (n : ℕ) : ((μ n).toMeasure.map F).map (fun y ↦ y i) =
        ((μ n).toMeasure.map (fun f : Paths ↦ f i.val)).map R := by
      rw [Measure.map_map (measurable_pi_apply i) cF.measurable,
        Measure.map_map cR.measurable (measurable_pi_apply i.val : Measurable (fun f : Paths ↦ f i.val))]
      rfl
    simpa only [hMap,Function.comp_def] using hRi
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hF ε hε
  obtain ⟨M,hM⟩ := (hK.image (continuous_norm : Continuous
    (fun y : Fin (m+1) → C(Icc a b,ℝ) ↦ ‖y‖))).bddAbove
  refine ⟨max 0 M,le_max_left _ _,fun n ↦ ?_⟩
  have hSub : {f : Paths | ∃ (i : Fin (m+1)) (x : ℝ), x ∈ Icc a b ∧ max 0 M < |f i.val x|} ⊆
      F ⁻¹' Kᶜ := by
    rintro f ⟨i,x,hx,hB⟩ hf
    have hF' : F f ∈ K := hf
    have hNorm : |f i.val x| ≤ ‖F f‖ :=
      (ContinuousMap.norm_coe_le_norm (F f i) ⟨x,hx⟩).trans (norm_le_pi_norm _ i)
    exact hB.not_ge (hNorm.trans ((hM ⟨_,hF',rfl⟩).trans (le_max_right _ _)))
  refine (measure_mono hSub).trans ?_
  rw [← Measure.map_apply cF.measurable hK.measurableSet.compl]
  exact hTail _ (mem_range_self n)

/-- The parabolic empirical mean inherits stationarity from the full restored ensemble. -/
theorem map_oyLargeDurationPrefixParabolicMean_spatial_shift {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (m : ℕ) (x : ℝ) :
    (oyLargeDurationRankedProbabilityLaw G).toMeasure.map (fun f ↦ kpzScaledPrefixParabolicMean m f x) =
      (oyLargeDurationRankedProbabilityLaw G).toMeasure.map (fun f ↦ kpzScaledPrefixParabolicMean m f 0) := by
  let V (f : Paths) := kpzScaledPrefixParabolicMean m f 0
  have mV : Measurable V := (continuous_kpzScaledPrefixParabolicMean m 0).measurable
  have mR (a : ℝ) : Measurable (oyLargeDurationRestoredRankedPaths G a) :=
    Measurable.of_eval fun j ↦ ContinuousMap.measurable_iff_eval.mpr fun y ↦
      ((ContinuousMap.measurable_eval (y+a)).comp
        ((measurable_pi_apply j).comp (measurable_oyLargeDurationRankedPaths G))).add_const _
  have h := congrArg (fun μ : Measure Paths ↦ μ.map V)
    (map_oyLargeDurationRestoredRankedPaths_spatial_shift G x)
  rw [Measure.map_map mV (mR x),Measure.map_map mV (mR 0)] at h
  have hV (a : ℝ) : V ∘ oyLargeDurationRestoredRankedPaths G a =
      (fun f ↦ kpzScaledPrefixParabolicMean m f a) ∘ oyLargeDurationRankedPaths G := by
    funext ω
    let f := oyLargeDurationRankedPaths G ω
    change gaussianVectorMean m (fun i : Fin (m+1) ↦ f i.val (0+a)+(0+a)^2)+0^2 =
      gaussianVectorMean m (fun i : Fin (m+1) ↦ f i.val a)+a^2
    have hN : (m:ℝ)+1 ≠ 0 := by positivity
    simp only [gaussianVectorMean, zero_add, zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [hV x,hV 0] at h
  change (whiteNoiseLaw.map (oyLargeDurationRankedPaths G)).map _ =
    (whiteNoiseLaw.map (oyLargeDurationRankedPaths G)).map _
  rwa [Measure.map_map (continuous_kpzScaledPrefixParabolicMean m x).measurable
    (measurable_oyLargeDurationRankedPaths G),Measure.map_map mV (measurable_oyLargeDurationRankedPaths G)]

/-- A tightly controlled finite prefix of the actual large-duration laws
implies eventual compact lower envelopes for the very next curve. -/
theorem exists_eventually_oyLargeDurationRankedPaths_next_compactFloor
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (m : ℕ) (h : ∀ i : Fin (m+1), IsTightMeasureSet (range fun n ↦
      (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure.map (fun f ↦ f i.val)))
    (l r : ℝ) (hlr : l ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℝ, ∀ᶠ n in atTop,
      (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure
        {f | ∃ x ∈ Icc l r, f (m+1) x < k} ≤ ENNReal.ofReal η := by
  let μ (n : ℕ) := oyLargeDurationRankedProbabilityLaw (G n)
  let c (n : ℕ) := (landscapeSHEInverseTemperature (τ n)).toNNReal
  have hc : Tendsto c atTop atTop := NNReal.tendsto_coe_atTop.1 (by
    simpa only [c,Function.comp_def,Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (hτ _)).le] using
      tendsto_landscapeSHEInverseTemperature.comp hScale)
  have hCap (a b : ℝ) (ε : ℝ) (hε : 0 < ε) := exists_kpzScaledPrefix_heightCap_of_tight μ m h a b
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have hM (ε : ℝ) (hε : 0 < ε) : ∃ B : ℝ, ∀ x : ℝ, ∀ᶠ n in atTop,
      (μ n).toMeasure {f | B < |kpzScaledPrefixParabolicMean m f x|} ≤ ENNReal.ofReal ε := by
    obtain ⟨B,_,hB⟩ := hCap 0 0 ε hε
    refine ⟨B,fun x ↦ Eventually.of_forall fun n ↦ ?_⟩
    let S : Set ℝ := {z | B < |z|}
    have mS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
    let V (y : ℝ) (f : Paths) := kpzScaledPrefixParabolicMean m f y
    have mV (y : ℝ) : Measurable (V y) := (continuous_kpzScaledPrefixParabolicMean m y).measurable
    have hStat := congrArg (fun ν : Measure ℝ ↦ ν S)
      (map_oyLargeDurationPrefixParabolicMean_spatial_shift (G n) m x)
    rw [Measure.map_apply (mV x) mS,Measure.map_apply (mV 0) mS] at hStat
    change (μ n).toMeasure (V x ⁻¹' S) ≤ _
    rw [hStat]
    refine (measure_mono ?_).trans (hB n)
    intro f hf
    by_contra hh
    have hSmall (i : Fin (m+1)) : |f i.val 0| ≤ B := le_of_not_gt fun h ↦ hh ⟨i,0,⟨le_rfl,le_rfl⟩,h⟩
    have hMean := abs_gaussianVectorMean_le m (fun i ↦ f i.val 0) hSmall
    have hf' : B < |gaussianVectorMean m (fun i ↦ f i.val 0)| := by
      simpa [V,S,kpzScaledPrefixParabolicMean] using hf
    exact hf'.not_ge hMean
  exact exists_eventually_kpzScaledNextRank_compactFloor μ m hc hM
    (fun a b ε hε ↦ by
      obtain ⟨B,hB,hH⟩ := hCap a b ε hε
      exact ⟨B,hB,Eventually.of_forall hH⟩)
    (fun n j a T hT ↦ oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n) (hG n) j 0 a T hT)
    l r hlr hη

end HalfSpaceKPZ.Polymer
