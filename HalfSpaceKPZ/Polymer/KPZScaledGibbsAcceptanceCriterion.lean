module

public import HalfSpaceKPZ.Polymer.KPZRankedHardGibbsLimit
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeLimitOrdering
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeReferenceTightness

/-! # Exact acceptance criteria for tightness and ordering of scaled KPZ blocks -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Read only the bridge endpoints and the nearest lower path, from the
whole line ensemble. -/
@[expose] def kpzScaledGibbsAcceptanceParameters (m : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : BrownianCompactOneLowerParameters m T :=
  oySpatialPrefixParameters m 0 a T (oySpatialTopBlockPrefixExterior m 0 a T f)

theorem continuous_kpzScaledGibbsAcceptanceParameters (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (kpzScaledGibbsAcceptanceParameters m a T) := (continuous_oySpatialPrefixParameters m 0 a T).comp
      (continuous_oySpatialTopBlockPrefixExterior m 0 a T)

theorem map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix {μ : Measure (ℕ → C(ℝ,ℝ))}
    [IsProbabilityMeasure μ] (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (h : let E := oySpatialTopBlockPrefixExterior m 0 a T
       μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
          (μ.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT c)) :
    μ.map (fun f ↦ (kpzScaledGibbsAcceptanceParameters m a T f,oySpatialTopBlockWindow m a T f)) =
      (μ.map (kpzScaledGibbsAcceptanceParameters m a T)).compProd
        (brownianSoftNearestLowerCompactKernel m (√2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 c)) := by
  let E := oySpatialTopBlockPrefixExterior m 0 a T
  let I := oySpatialTopBlockWindow m a T
  let P := oySpatialPrefixParameters m 0 a T
  let K := kpzScaledSoftPrefixKernel m 0 a hT c
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let L := brownianSoftNearestLowerCompactKernel m (√2) hT H
  let _ : IsMarkovKernel L := isMarkovKernel_brownianSoftNearestLowerCompactKernel m (√2) hT H
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c)
  have mE : Measurable E := (continuous_oySpatialTopBlockPrefixExterior m 0 a T).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow m a T).measurable
  have mP : Measurable P := (continuous_oySpatialPrefixParameters m 0 a T).measurable
  let A : OYSpatialTopBlockPrefixExterior m 0 a T × (Fin (m+1) → C(Iic T,ℝ)) →
      BrownianCompactOneLowerParameters m T × (Fin (m+1) → C(Iic T,ℝ)) := fun q ↦ (P q.1,q.2)
  have mA : Measurable A := (mP.comp measurable_fst).prodMk measurable_snd
  have hFactor : ∀ q, K q = L (P q) := kpzScaledSoftPrefixKernel_apply _ _ _ _ _
  have h := congrArg (fun μ : Measure _ ↦ μ.map A) h
  change (μ.map (fun f ↦ (E f,I f))).map A = ((μ.map E).compProd K).map A at h
  rw [map_compProd_keep_interior_of_factor (μ.map E) mP K L hFactor,Measure.map_map mP mE,
    Measure.map_map mA (mE.prodMk mI)] at h
  exact h

private theorem map_oySpatialTopBlockWindow_eq_softNearestLower_of_prefix {μ : Measure (ℕ → C(ℝ,ℝ))}
    [IsProbabilityMeasure μ] (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (h : let E := oySpatialTopBlockPrefixExterior m 0 a T
       μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
          (μ.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT c)) :
    μ.map (oySpatialTopBlockWindow m a T) =
      ((μ.map (kpzScaledGibbsAcceptanceParameters m a T)).compProd
        (brownianSoftNearestLowerCompactKernel m (√2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 c))).map Prod.snd := by
  have h := congrArg (fun ν : Measure _ ↦ ν.map Prod.snd)
    (map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix m a hT c h)
  rw [Measure.map_map measurable_snd
    ((continuous_kpzScaledGibbsAcceptanceParameters m a T).measurable.prodMk
      (continuous_oySpatialTopBlockWindow m a T).measurable)] at h
  exact h

/-- Low-tail control for the actual scaled conditional acceptances forces
strict order at the deterministic endpoints of the limiting Gibbs law. -/
theorem ae_strictAnti_of_tendsto_kpzScaledSoftGibbs_of_acceptance
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))} {μs : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto μs atTop (𝓝 μ)) {c : ℕ → ℝ≥0} (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    (hResample : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior m 0 a T
      let I := oySpatialTopBlockWindow m a T
      ∀ᶠ n in atTop, (μs n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((μs n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT (c n)))
    (hAcceptance : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) (η : ℝ≥0∞), 0 < η → ∃ δ : ℝ≥0∞,
      δ ≠ 0 ∧ ∀ᶠ n in atTop, (μs n).toMeasure
        {f | brownianSoftNearestLowerAcceptance m (√2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 (c n))
          (kpzScaledGibbsAcceptanceParameters m a T f) < δ} ≤ η) :
    ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x) := by
  intro x
  have hAdj (j : ℕ) : ∀ᵐ f ∂μ.toMeasure, f (j+1) x < f j x := by
    let m := j+1
    let a := x-1
    let T : ℝ≥0 := 2
    let s : ℝ≥0 := 1
    have hs : 0 < s := by norm_num [s]
    have hsT : s < T := by norm_num [s,T]
    let hT := hs.trans hsT
    let I := oySpatialTopBlockWindow m a T
    let P := kpzScaledGibbsAcceptanceParameters m a T
    let ν (n : ℕ) := (μs n).map P
    have hI : Continuous I := continuous_oySpatialTopBlockWindow m a T
    have hP : Continuous P := continuous_kpzScaledGibbsAcceptanceParameters m a T
    have hL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hI
    have hLaw : ∀ᶠ n in atTop, ((μs n).map I).toMeasure =
        ((ν n).toMeasure.compProd (brownianSoftNearestLowerCompactKernel m (√2) hT
          (scaledPrefactorExponentialBridgeHamiltonian 2 (c n)))).map Prod.snd := by
      filter_upwards [hResample m a T hT] with n hn
      exact map_oySpatialTopBlockWindow_eq_softNearestLower_of_prefix m a hT (c n) hn
    have hAcc : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ n in atTop,
        (ν n).toMeasure {p | brownianSoftNearestLowerAcceptance m (√2) hT
          (scaledPrefactorExponentialBridgeHamiltonian 2 (c n)) p < δ} ≤ η := by
      intro η hη
      obtain ⟨δ,hδ,hA⟩ := hAcceptance m a T hT η hη
      refine ⟨δ,hδ,hA.mono fun n hn ↦ ?_⟩
      change (μs n).toMeasure.map P _ ≤ _
      rw [Measure.map_apply hP.measurable (measurableSet_lt
        (measurable_brownianSoftNearestLowerAcceptance _ _ _ _) measurable_const)]
      exact hn
    have hStrict := ae_strictAnti_at_interior_of_tendsto_softNearestLower (σ := √2) (κ := 2)
      (by positivity) (by norm_num) hs hsT hc ν hL hLaw hAcc
    have hStrict' : ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i ↦ I f i ⟨s,hsT.le⟩) :=
      ae_of_ae_map hI.measurable.aemeasurable hStrict
    let i : Fin m := ⟨j,Nat.lt_succ_self j⟩
    filter_upwards [hStrict'] with f hf
    have h := hf i.castSucc_lt_succ
    change f (j+1) (x-1+(1:ℝ)) < f j (x-1+(1:ℝ)) at h
    simpa only [sub_add_cancel] using h
  filter_upwards [ae_all_iff.mpr hAdj] with f hf
  exact strictAnti_nat_of_succ_lt hf

/-- Tight pinned endpoint vectors and tight reciprocal acceptances imply
compact path tightness of the exact KPZ top-block law. -/
theorem isTightMeasureSet_kpzScaledTopBlockWindow_of_endpoints_acceptance
    (μs : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (c : ℕ → ℝ≥0) (m : ℕ) (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T)
    (hResample : ∀ n,
      let E := oySpatialTopBlockPrefixExterior m 0 a T
      (μs n).toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        ((μs n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT (c n)))
    (hEnd : IsTightMeasureSet (range fun n ↦ (μs n).toMeasure.map
      (fun f ↦ (kpzScaledGibbsAcceptanceParameters m a T f).1)))
    (hAcceptance : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop,
      (μs n).toMeasure {f | brownianSoftNearestLowerAcceptance m (√2) hT
        (scaledPrefactorExponentialBridgeHamiltonian 2 (c n)) (kpzScaledGibbsAcceptanceParameters m a T f) < δ} ≤ η) :
    IsTightMeasureSet (range fun n ↦ (μs n).toMeasure.map (oySpatialTopBlockWindow m a T)) := by
  let P := kpzScaledGibbsAcceptanceParameters m a T
  let ν (n : ℕ) := (μs n).map P
  have hP : Continuous P := continuous_kpzScaledGibbsAcceptanceParameters m a T
  have hEnd' : IsTightMeasureSet (range fun n ↦ (ν n).toMeasure.map Prod.fst) := by
    change IsTightMeasureSet (range fun n ↦ ((μs n).toMeasure.map P).map Prod.fst)
    simpa only [Measure.map_map measurable_fst hP.measurable,Function.comp_def] using hEnd
  have hZ (η : ℝ≥0∞) (hη : 0 < η) : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop,
      (ν n).toMeasure {p | brownianSoftNearestLowerAcceptance m (√2) hT
        (scaledPrefactorExponentialBridgeHamiltonian 2 (c n)) p < δ} ≤ η := by
    obtain ⟨δ,hδ,hδ₁,hA⟩ := hAcceptance η hη
    refine ⟨δ,hδ,hδ₁,hA.mono fun n hn ↦ ?_⟩
    change (μs n).toMeasure.map P _ ≤ _
    rw [Measure.map_apply hP.measurable (measurableSet_lt
      (measurable_brownianSoftNearestLowerAcceptance _ _ _ _) measurable_const)]
    exact hn
  have h := isTightMeasureSet_softNearestLowerCompact_of_endpoints_acceptance (√2) hT
    (fun n ↦ scaledPrefactorExponentialBridgeHamiltonian 2 (c n))
    (fun n ↦ scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _)
    ν hEnd' hZ
  have hLaw (n : ℕ) : ((ν n).toMeasure.compProd (brownianSoftNearestLowerCompactKernel m (√2) hT
      (scaledPrefactorExponentialBridgeHamiltonian 2 (c n)))).map Prod.snd =
      (μs n).toMeasure.map (oySpatialTopBlockWindow m a T) :=
    (map_oySpatialTopBlockWindow_eq_softNearestLower_of_prefix m a hT (c n) (hResample n)).symm
  simpa only [hLaw] using h

end HalfSpaceKPZ.Polymer
