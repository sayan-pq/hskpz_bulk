module

public import HalfSpaceKPZ.Polymer.KPZScaledBlockGap
public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceParameterLimit
public import HalfSpaceKPZ.Polymer.KPZActualSoftGibbs
public import HalfSpaceKPZ.Polymer.KPZScaledRankUpperTail
public import HalfSpaceKPZ.Polymer.KPZRankedConvergenceFromOrigin

/-! # All-rank Gibbs normalizers from compact tightness and adjacent ordering -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Tightness of the actual ranked compact-open path laws and asymptotic
non-reversal of adjacent ranks give the normalizer lower-tail bounds at
every width. The strict endpoint gaps are obtained from the midpoint estimate. -/
theorem exists_eventually_oyLargeDurationRankedPaths_acceptance_of_tightness_reverseOrder
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hTight : IsTightMeasureSet (range fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure))
    (hReverse : ∀ (k : ℕ) (x : ℝ), Tendsto (fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure
      {p | p k x ≤ p (k+1) x}) atTop (𝓝 0))
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
      kpzScaledWindowAcceptance m a hT (landscapeSHEInverseTemperature (τ n)).toNNReal
        (oyLargeDurationRankedPaths (G n) ω) < δ} ≤ η := by
  let μ (n : ℕ) := oyLargeDurationRankedProbabilityLaw (G n)
  let P := kpzScaledGibbsAcceptanceParameters m a T
  let X := BrownianCompactOneLowerParameters m T
  have cP := continuous_kpzScaledGibbsAcceptanceParameters m a T
  refine exists_eventually_oyLargeDurationRankedPaths_acceptance_of_tight_parameters τ hτ hScale G m a hT ?_ ?_ hη
  · have h := hTight.map cP
    rw [← Set.range_comp'] at h
    exact h
  · intro u hu ν hν
    have hPair (k : ℕ) (x : ℝ) (E : X → ℝ × ℝ) (cE : Continuous E)
        (hE : E ∘ P = kpzAdjacentPairAt k x) : ∀ᵐ p ∂ν.toMeasure, (E p).2 < (E p).1 := by
      have hPoint (i : Fin (k+1)) (y : ℝ) :
          IsTightMeasureSet (range fun n ↦ (μ (u n)).toMeasure.map (fun f ↦ f i.val y)) := by
        have h : IsTightMeasureSet (range fun n ↦ (μ (u n)).toMeasure) := by
          apply hTight.subset
          rintro _ ⟨n,rfl⟩
          exact mem_range_self (u n)
        have ht := h.map ((continuous_eval_const y).comp (continuous_apply i.val))
        rw [← Set.range_comp'] at ht
        exact ht
      have hMap (n : ℕ) : ((μ (u n)).map P).map E = (μ (u n)).map (kpzAdjacentPairAt k x) := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ProbabilityMeasure.toMeasure_map]
        rw [Measure.map_map cE.measurable cP.measurable,hE]
      have hPairLim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν cE
      change Tendsto (fun n ↦ ((μ (u n)).map P).map E) atTop (𝓝 (ν.map E)) at hPairLim
      simp_rw [hMap] at hPairLim
      have hGibbs := Eventually.of_forall (f := atTop) fun n ↦
        oyLargeDurationRankedPaths_actualPrefixScaledSoftGibbs (G (u n)) k 0 (x-1) 2 (by norm_num)
      have hOrder := ae_strict_kpzScaledAdjacentPair_limit (μ ∘ u) k x
        (fun n ↦ (landscapeSHEInverseTemperature (τ (u n))).toNNReal) hPoint hGibbs
        ((hReverse k x).comp hu) hPairLim
      exact ae_of_ae_map cE.measurable.aemeasurable hOrder
    have hLeft : ∀ᵐ p ∂ν.toMeasure, StrictAnti p.1.1 := by
      simp only [Fin.strictAnti_iff_succ_lt]
      apply ae_all_iff.mpr
      intro i
      let E (p : X) := (p.1.1 i.castSucc,p.1.1 i.succ)
      have cE : Continuous E := ((continuous_apply _).comp continuous_fst.fst).prodMk
        ((continuous_apply _).comp continuous_fst.fst)
      exact hPair i.val a E cE rfl
    have hRight : ∀ᵐ p ∂ν.toMeasure, StrictAnti p.1.2 := by
      simp only [Fin.strictAnti_iff_succ_lt]
      apply ae_all_iff.mpr
      intro i
      let E (p : X) := (p.1.2 i.castSucc,p.1.2 i.succ)
      have cE : Continuous E := ((continuous_apply _).comp continuous_fst.snd).prodMk
        ((continuous_apply _).comp continuous_fst.snd)
      exact hPair i.val (a+(T:ℝ)) E cE rfl
    let s₀ : Iic T := ⟨0,show (0:ℝ≥0) ≤ T from bot_le⟩
    let s₁ : Iic T := ⟨T,le_rfl⟩
    let E₀ (p : X) := (p.1.1 (Fin.last m),p.2 s₀)
    let E₁ (p : X) := (p.1.2 (Fin.last m),p.2 s₁)
    have cE₀ : Continuous E₀ := ((continuous_apply _).comp continuous_fst.fst).prodMk
      ((continuous_eval_const s₀).comp continuous_snd)
    have cE₁ : Continuous E₁ := ((continuous_apply _).comp continuous_fst.snd).prodMk
      ((continuous_eval_const s₁).comp continuous_snd)
    have hE₀ : E₀ ∘ P = kpzAdjacentPairAt m a := by
      funext f
      change (f m a,f (m+1) (a+0)) = (f m a,f (m+1) a)
      rw [add_zero]
    filter_upwards [hLeft,hRight,hPair m a E₀ cE₀ hE₀,hPair m (a+(T:ℝ)) E₁ cE₁ rfl] with p h₀ h₁ h₂ h₃
    exact ⟨h₀,h₁,h₂,h₃⟩

private theorem isTightMeasureSet_oyLargeDurationRankedPaths_point_of_tightness
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hTight : IsTightMeasureSet (range fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure))
    (k : ℕ) (x : ℝ) :
    IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω k x)) := by
  let E (p : ℕ → C(ℝ,ℝ)) := p k x
  have cE : Continuous E := (continuous_eval_const x).comp (continuous_apply k)
  have h := hTight.map cE
  rw [← Set.range_comp'] at h
  change IsTightMeasureSet (range fun n ↦ (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map E) at h
  simp_rw [Measure.map_map cE.measurable (measurable_oyLargeDurationRankedPaths _)] at h
  exact h

/-- Once the ranked laws are compact-open tight, the actual Gibbs
normalizers have lower tails bounded uniformly on every deterministic window. -/
theorem exists_eventually_oyLargeDurationRankedPaths_acceptance_of_tightness
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hTight : IsTightMeasureSet (range fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure))
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
      kpzScaledWindowAcceptance m a hT (landscapeSHEInverseTemperature (τ n)).toNNReal
        (oyLargeDurationRankedPaths (G n) ω) < δ} ≤ η := by
  refine exists_eventually_oyLargeDurationRankedPaths_acceptance_of_tightness_reverseOrder
    τ hτ hScale G hTight (fun k x ↦ ?_) m a hT hη
  have h := tendsto_measure_oyLargeDurationAdjacentGap_ge_zero τ hτ hScale G
    (fun n ↦ oyGaussianRankedPathVersion_topBlockSoftGibbs (G n)) k
    (fun j y ↦ isTightMeasureSet_oyLargeDurationRankedPaths_point_of_tightness τ hτ G hTight j.val y)
    (r := 0) le_rfl x
  let E : Set (ℕ → C(ℝ,ℝ)) := {p | p k x ≤ p (k+1) x}
  have mE : MeasurableSet E := measurableSet_le
    ((continuous_eval_const x).comp (continuous_apply k)).measurable
    ((continuous_eval_const x).comp (continuous_apply (k+1))).measurable
  have hMap (n : ℕ) : (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure E =
      whiteNoiseLaw {ω | 0 ≤ oyLargeDurationRankedPaths (G n) ω (k+1) x-oyLargeDurationRankedPaths (G n) ω k x} := by
    change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))) E = _
    rw [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n)) mE]
    congr 1
    ext ω
    exact sub_nonneg.symm
  change Tendsto (fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure E) atTop (𝓝 0)
  simp_rw [hMap]
  exact h

/-- Compact-open tightness of the actual ranked laws and convergence of
the top path suffice for convergence of the entire ranked ensemble. -/
theorem tendsto_oyLargeDurationRankedProbabilityLaw_of_tightness_topProfile
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hTight : IsTightMeasureSet (range fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure))
    (hTop : Tendsto (fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0))
      atTop (𝓝 (parabolicAiryRankedProbabilityLaw.map (fun f ↦ f 0)))) :
    Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop
      (𝓝 parabolicAiryRankedProbabilityLaw) := by
  apply tendsto_oyLargeDurationRankedProbabilityLaw_of_origin_tests τ hτ hScale G
    (fun k ↦ isTightMeasureSet_oyLargeDurationRankedPaths_point_of_tightness τ hτ G hTight k 0) _ hTop
  intro m j η hη
  exact exists_eventually_oyLargeDurationRankedPaths_acceptance_of_tightness τ hτ hScale G hTight m 0
    (T := ((j+1:ℕ):ℝ≥0)) (by positivity) hη

/-- Any ranked subsequential limit selected from a tight actual ensemble
has the exact hard Brownian Gibbs law and simultaneous strict ordering. -/
theorem oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs_of_tightness
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hTight : IsTightMeasureSet (range fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    (∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x)) ∧
    (∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT)) := by
  let c (n : ℕ) := (landscapeSHEInverseTemperature (τ n)).toNNReal
  have hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop := by
    have he (n : ℕ) : (c n:ℝ) = landscapeSHEInverseTemperature (τ n) :=
      Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (hτ n)).le
    simpa only [he,Function.comp_def] using tendsto_landscapeSHEInverseTemperature.comp hScale
  have hGibbs (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :=
    Eventually.of_forall (f := atTop) fun n ↦
      oyLargeDurationRankedPaths_actualPrefixScaledSoftGibbs (G n) m k a T hT
  have hOrdered := ae_strictAnti_of_tendsto_kpzScaledSoftGibbs_of_acceptance hμ hc
    (fun m a T hT ↦ hGibbs m 0 a T hT) ?_
  · have hHard := kpzHardGibbs_of_tendsto_scaledSoftGibbs hμ hc hOrdered hGibbs
    exact ⟨ae_strictAnti_paths_of_kpzHardGibbs hOrdered hHard,hHard⟩
  · intro m a T hT η hη
    obtain ⟨δ,hδ,_,hEv⟩ := exists_eventually_oyLargeDurationRankedPaths_acceptance_of_tightness
      τ hτ hScale G hTight m a hT hη
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hEv] with n hn
    change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))) {f | kpzScaledWindowAcceptance m a hT (c n) f < δ} ≤ η
    rw [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n))
      (measurableSet_lt (measurable_kpzScaledWindowAcceptance m a hT (c n)) measurable_const)]
    exact hn

end HalfSpaceKPZ.Polymer
