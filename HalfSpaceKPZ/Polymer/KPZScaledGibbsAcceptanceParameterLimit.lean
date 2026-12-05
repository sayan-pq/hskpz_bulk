module

public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceStationarity
public import HalfSpaceKPZ.Polymer.KPZRankedSubsequentialIdentification
public import HalfSpaceKPZ.Probability.BrownianSoftAcceptanceStrictLimit

/-! # Acceptance tails from compatible limits of the actual window data -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : CompactSpace (Iic T : Set ℝ≥0) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Icc_bot] using (isCompact_Icc (a := (⊥:ℝ≥0)) (b := T))

/-- Weak convergence of the compact exterior data, with strict gaps at both
endpoints in the limit, suffices to bound the actual normalizer away from zero
in probability. -/
theorem exists_eventually_oyLargeDurationRankedPaths_acceptance_of_parameters_limit
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n)) (m : ℕ) (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T) {μ : ProbabilityMeasure (BrownianCompactOneLowerParameters m T)}
    (hμ : Tendsto (fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).map
      (kpzScaledGibbsAcceptanceParameters m a T)) atTop (𝓝 μ))
    (hStrict : ∀ᵐ p ∂μ.toMeasure,
      StrictAnti p.1.1 ∧ StrictAnti p.1.2 ∧ p.2 ⟨0,show (0:ℝ≥0) ≤ T from bot_le⟩ < p.1.1 (Fin.last m) ∧
        p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
      kpzScaledWindowAcceptance m a hT (landscapeSHEInverseTemperature (τ n)).toNNReal
        (oyLargeDurationRankedPaths (G n) ω) < δ} ≤ η := by
  let c (n : ℕ) := (landscapeSHEInverseTemperature (τ n)).toNNReal
  have hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop := by
    have hEq (n : ℕ) : (c n:ℝ) = landscapeSHEInverseTemperature (τ n) :=
      Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (hτ n)).le
    simpa only [hEq,Function.comp_def] using tendsto_landscapeSHEInverseTemperature.comp hScale
  have hGood : ∀ᵐ p ∂μ.toMeasure, 0 < brownianHardNearestLowerAcceptance m (Real.sqrt 2) hT p := by
    filter_upwards [hStrict] with p hp
    exact brownianHardNearestLowerAcceptance_pos (by positivity) hT p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  obtain ⟨δ,hδ,hδt,hEv⟩ := exists_eventually_smallSoftAcceptance_le_of_tendsto_parameters
    (by norm_num : (0:ℝ)<2) hT hc hμ hGood hη
  refine ⟨δ,hδ,hδt,?_⟩
  filter_upwards [hEv] with n hn
  let D : Set (BrownianCompactOneLowerParameters m T) := {p |
    brownianSoftNearestLowerAcceptance m (Real.sqrt 2) hT
      (scaledPrefactorExponentialBridgeHamiltonian 2 (c n)) p < δ}
  have mD : MeasurableSet D := measurableSet_lt (measurable_brownianSoftNearestLowerAcceptance _ _ _ _)
    measurable_const
  have mP := (continuous_kpzScaledGibbsAcceptanceParameters m a T).measurable
  have mG := measurable_oyLargeDurationRankedPaths (G n)
  change ((oyLargeDurationRankedProbabilityLaw (G n)).map
    (kpzScaledGibbsAcceptanceParameters m a T)).toMeasure D ≤ η at hn
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply mP mD] at hn
  change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n)))
    ((kpzScaledGibbsAcceptanceParameters m a T) ⁻¹' D) ≤ η at hn
  rw [Measure.map_apply mG (mP mD)] at hn
  exact hn

/-- Tightness of the actual exterior data and strict endpoint gaps in its
subsequential limits suffice for a uniform lower-tail bound. -/
theorem exists_eventually_oyLargeDurationRankedPaths_acceptance_of_tight_parameters
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n)) (m : ℕ) (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T)
    (hTight : IsTightMeasureSet (range fun n ↦ ((oyLargeDurationRankedProbabilityLaw (G n)).map
      (kpzScaledGibbsAcceptanceParameters m a T)).toMeasure))
    (hStrict : ∀ (u : ℕ → ℕ), Tendsto u atTop atTop → ∀ (μ : ProbabilityMeasure (BrownianCompactOneLowerParameters m T)),
      Tendsto (fun n ↦ (oyLargeDurationRankedProbabilityLaw (G (u n))).map
        (kpzScaledGibbsAcceptanceParameters m a T)) atTop (𝓝 μ) →
      ∀ᵐ p ∂μ.toMeasure,
        StrictAnti p.1.1 ∧ StrictAnti p.1.2 ∧ p.2 ⟨0,show (0:ℝ≥0) ≤ T from bot_le⟩ < p.1.1 (Fin.last m) ∧
          p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
      kpzScaledWindowAcceptance m a hT (landscapeSHEInverseTemperature (τ n)).toNNReal
        (oyLargeDurationRankedPaths (G n) ω) < δ} ≤ η := by
  let A (n : ℕ) (δ : ℝ≥0∞) := whiteNoiseLaw {ω |
    kpzScaledWindowAcceptance m a hT (landscapeSHEInverseTemperature (τ n)).toNNReal
      (oyLargeDurationRankedPaths (G n) ω) < δ}
  change ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, A n δ ≤ η
  by_contra hBad
  let d (n : ℕ) := ((↑(n+1) : ℝ≥0∞))⁻¹
  have hd : Tendsto d atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hPick (j : ℕ) : ∃ n ≥ j, η < A n (d j) := by
    by_contra! h
    exact hBad ⟨d j, by simp [d], by simp [d], eventually_atTop.mpr ⟨j,h⟩⟩
  choose u hU hBadU using hPick
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono hU tendsto_id
  let P (n : ℕ) := (oyLargeDurationRankedProbabilityLaw (G n)).map (kpzScaledGibbsAcceptanceParameters m a T)
  have hCompact : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight using 1
    ext ρ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  obtain ⟨μ,_,v,hv,hμ⟩ := hCompact.tendsto_subseq (x := P ∘ u)
    (fun n ↦ subset_closure (mem_range_self (u n)))
  have hw : Tendsto (u ∘ v) atTop atTop := hu.comp hv.tendsto_atTop
  obtain ⟨δ,hδ,_,hA⟩ := exists_eventually_oyLargeDurationRankedPaths_acceptance_of_parameters_limit
    (τ ∘ u ∘ v) (fun n ↦ hτ (u (v n))) (hScale.comp hw) (fun n ↦ G (u (v n))) m a hT
      hμ (hStrict (u ∘ v) hw μ hμ) hη
  have hD := (hd.comp hv.tendsto_atTop) (Iio_mem_nhds (pos_iff_ne_zero.mpr hδ))
  obtain ⟨n,hn,hδn⟩ := (hA.and hD).exists
  refine (not_lt_of_ge ((measure_mono ?_).trans hn)) (hBadU (v n))
  intro ω hω
  exact hω.trans (show d (v n) < δ from hδn)

end HalfSpaceKPZ.Polymer
