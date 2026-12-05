module

public import HalfSpaceKPZ.Polymer.CompactOpenChartLawTightness
public import HalfSpaceKPZ.Polymer.KPZRankedSubsequentialIdentification

/-! # From fixed-window acceptance estimates to full ranked KPZ convergence -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
local instance (T : ℝ≥0) : CompactSpace (Iic T : Set ℝ≥0) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Icc_bot] using (isCompact_Icc (a := (⊥:ℝ≥0)) (b := T))

private def shiftedUnitChart (q : ℚ) : C(Iic (1:ℝ≥0),ℝ) :=
  ⟨fun u ↦ (q:ℝ)+(u.val:ℝ),by fun_prop⟩

private theorem injective_shiftedUnitChart (q : ℚ) : Function.Injective (shiftedUnitChart q) := by
  intro u v huv
  apply Subtype.ext
  apply NNReal.eq
  exact add_left_cancel huv

private theorem exists_shiftedUnitChart_mem_nhds (x : ℝ) :
    ∃ q, range (shiftedUnitChart q) ∈ 𝓝 x := by
  obtain ⟨q,hq₀,hq₁⟩ := exists_rat_btwn (x := x-1) (y := x) (by linarith)
  have hI : x ∈ Ioo (q:ℝ) ((q:ℝ)+1) := ⟨hq₁,by linarith only [hq₀]⟩
  refine ⟨q,mem_of_superset (isOpen_Ioo.mem_nhds hI) ?_⟩
  intro y hy
  let u : Iic (1:ℝ≥0) := ⟨(y-(q:ℝ)).toNNReal,by
    apply Real.toNNReal_le_iff_le_coe.mpr
    change y-(q:ℝ) ≤ 1
    linarith [hy.2]⟩
  refine ⟨u,?_⟩
  change (q:ℝ)+((y-(q:ℝ)).toNNReal:ℝ) = y
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hy.1.le)]
  ring

/-- Tightness of all deterministic compact top-block windows implies
tightness of the full countable ranked compact-open laws. -/
theorem isTightMeasureSet_rankedPathLaw_of_topBlockWindows
    (μ : ℕ → Measure (ℕ → C(ℝ,ℝ)))
    (h : ∀ (m : ℕ) (q : ℚ), IsTightMeasureSet (range fun n ↦
      (μ n).map (oySpatialTopBlockWindow m (q:ℝ) 1))) :
    IsTightMeasureSet (range μ) := by
  apply isTightMeasureSet_pi_of_coordinate μ
  intro m
  let ν (n : ℕ) := (μ n).map (fun f ↦ f m)
  apply isTightMeasureSet_continuousMap_of_chartLaws shiftedUnitChart injective_shiftedUnitChart
    exists_shiftedUnitChart_mem_nhds ν
  intro q
  let I := oySpatialTopBlockWindow m (q:ℝ) 1
  let V (f : Fin (m+1) → C(Iic (1:ℝ≥0),ℝ)) := f (Fin.last m)
  have hV : Continuous V := continuous_apply _
  apply ((h m q).map hV).subset
  rintro _ ⟨n,rfl⟩
  refine ⟨(μ n).map I,mem_range_self n,?_⟩
  change ((μ n).map I).map V = ((μ n).map (fun f ↦ f m)).map
    (fun f : C(ℝ,ℝ) ↦ f.comp (shiftedUnitChart q))
  rw [Measure.map_map hV.measurable (continuous_oySpatialTopBlockWindow m (q:ℝ) 1).measurable,
    Measure.map_map (ContinuousMap.continuous_precomp (shiftedUnitChart q)).measurable
      (measurable_pi_apply m)]
  rfl

/-- Tight pinned endpoint laws and uniform lower tails of the exact Gibbs
normalizing masses yield compact-open tightness of all actual ranked paths. -/
theorem isTightMeasureSet_oyLargeDurationRankedProbabilityLaw_of_acceptance
    (hToda : ActualOYRankedTodaBridgeLaw) (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hEnds : ∀ (m : ℕ) (q : ℚ), IsTightMeasureSet (range fun n ↦
      (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure.map
        (fun f ↦ (kpzScaledGibbsAcceptanceParameters m (q:ℝ) 1 f).1)))
    (hAcceptance : ∀ (m : ℕ) (q : ℚ) (η : ℝ≥0∞), 0 < η → ∃ δ : ℝ≥0∞,
      δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
        brownianSoftNearestLowerAcceptance m (Real.sqrt 2) (T := 1) zero_lt_one
          (scaledPrefactorExponentialBridgeHamiltonian 2 (landscapeSHEInverseTemperature (τ n)).toNNReal)
          (kpzScaledGibbsAcceptanceParameters m (q:ℝ) 1 (oyLargeDurationRankedPaths (G n) ω)) < δ} ≤ η) :
    IsTightMeasureSet (range fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure) := by
  let μ (n) := oyLargeDurationRankedProbabilityLaw (G n)
  let c (n) := (landscapeSHEInverseTemperature (τ n)).toNNReal
  apply isTightMeasureSet_rankedPathLaw_of_topBlockWindows
  intro m q
  refine isTightMeasureSet_kpzScaledTopBlockWindow_of_endpoints_acceptance μ c m (q:ℝ) zero_lt_one
    (fun n ↦ oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n)
      (oyGaussianRankedPathVersion_topBlockSoftGibbs_of_todaBridge hToda (G n)) m 0 (q:ℝ) 1 zero_lt_one)
    (hEnds m q) ?_
  intro η hη
  obtain ⟨δ,hδ,hδt,hev⟩ := hAcceptance m q η hη
  refine ⟨δ,hδ,hδt,?_⟩
  filter_upwards [hev] with n hn
  change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))) _ ≤ η
  rw [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n))]
  · exact hn
  · exact measurableSet_lt ((measurable_brownianSoftNearestLowerAcceptance m (Real.sqrt 2)
      (T := 1) zero_lt_one (scaledPrefactorExponentialBridgeHamiltonian 2 (c n))).comp
        (continuous_kpzScaledGibbsAcceptanceParameters m (q:ℝ) 1).measurable) measurable_const

/-- The full ranked compact-open limit follows from finite Toda resampling,
tight endpoint vectors, the soft acceptance bounds and the joint top profile limit. -/
theorem tendsto_oyLargeDurationRankedProbabilityLaw_of_acceptance_topProfile
    (hToda : ActualOYRankedTodaBridgeLaw) (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n)
    (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hEnds : ∀ (m : ℕ) (q : ℚ), IsTightMeasureSet (range fun n ↦
      (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure.map
        (fun f ↦ (kpzScaledGibbsAcceptanceParameters m (q:ℝ) 1 f).1)))
    (hAcceptance : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) (η : ℝ≥0∞), 0 < η → ∃ δ : ℝ≥0∞,
      δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
        brownianSoftNearestLowerAcceptance m (Real.sqrt 2) hT
          (scaledPrefactorExponentialBridgeHamiltonian 2 (landscapeSHEInverseTemperature (τ n)).toNNReal)
          (kpzScaledGibbsAcceptanceParameters m a T (oyLargeDurationRankedPaths (G n) ω)) < δ} ≤ η)
    (hTop : Tendsto (fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0))
      atTop (𝓝 (parabolicAiryRankedProbabilityLaw.map (fun f ↦ f 0)))) :
    Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop
      (𝓝 parabolicAiryRankedProbabilityLaw) := by
  let μ (n) := oyLargeDurationRankedProbabilityLaw (G n)
  have hT := isTightMeasureSet_oyLargeDurationRankedProbabilityLaw_of_acceptance hToda τ hτ G hEnds
    (fun m q η hη ↦ hAcceptance m (q:ℝ) 1 zero_lt_one η hη)
  have hC : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hT using 1
    ext ρ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨μ n,mem_range_self n,rfl⟩
  change Tendsto μ atTop (𝓝 parabolicAiryRankedProbabilityLaw)
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨ρ,_,v,hv,hρ⟩ := hC.tendsto_subseq (x := μ ∘ u)
    (fun n ↦ subset_closure (mem_range_self (u n)))
  let w := u ∘ v
  have hw : Tendsto w atTop atTop := hu.comp hv.tendsto_atTop
  have hρ' : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G (w n))) atTop (𝓝 ρ) := hρ
  have he := eq_parabolicAiryRankedProbabilityLaw_of_oyLargeDurationCluster hToda (τ ∘ w)
    (fun n ↦ hτ (w n)) (hScale.comp hw) (fun n ↦ G (w n)) hρ' ?_ (hTop.comp hw)
  · exact ⟨v,by simpa only [he,Function.comp_def] using hρ⟩
  · intro m a T hT η hη
    obtain ⟨δ,hδ,_,hev⟩ := hAcceptance m a T hT η hη
    exact ⟨δ,hδ,hw.eventually hev⟩

end HalfSpaceKPZ.Polymer
