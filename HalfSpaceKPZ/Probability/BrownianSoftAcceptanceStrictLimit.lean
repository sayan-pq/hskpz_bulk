module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptance
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Compact

/-! # Positivity of the normalizing mass near compatible limiting data -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : CompactSpace (Iic T : Set ℝ≥0) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Icc_bot] using (isCompact_Icc (a := (⊥:ℝ≥0)) (b := T))

/-- The avoidance probability before normalizing the hard bridge law. -/
def brownianHardNearestLowerAcceptance (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianCompactOneLowerParameters m T) : ℝ≥0∞ :=
  let q := brownianCompactOneLowerBandParameters m T p
  brownianBridgeFamilyReferenceKernel σ hT q
    (brownianBridgeBandEvent T q.2.2.1 q.2.2.2)

theorem brownianHardNearestLowerAcceptance_pos {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianCompactOneLowerParameters m T)
    (h₀ : StrictAnti p.1.1) (h₁ : StrictAnti p.1.2)
    (hL₀ : p.2 ⟨0,show (0:ℝ≥0) ≤ T from bot_le⟩ < p.1.1 (Fin.last m))
    (hL₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) :
    0 < brownianHardNearestLowerAcceptance m σ hT p := by
  let q := brownianCompactOneLowerBandParameters m T p
  apply brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT q h₀ h₁
  · intro i j
    change p.2 ⟨min 0 T,_⟩ < p.1.1 i
    have he : (⟨min 0 T,min_le_right _ _⟩ : Iic T) = ⟨0,show (0:ℝ≥0) ≤ T from bot_le⟩ :=
      Subtype.ext (min_eq_left bot_le)
    rw [he]
    exact hL₀.trans_le (h₀.antitone (Fin.le_last i))
  · intro i j
    change p.2 ⟨min T T,_⟩ < p.1.2 i
    have he : (⟨min T T,min_le_right _ _⟩ : Iic T) = ⟨T,le_rfl⟩ := Subtype.ext (min_self _)
    rw [he]
    exact hL₁.trans_le (h₁.antitone (Fin.le_last i))

/-- Along any sequence of moving data, the soft mass eventually exceeds
each strictly smaller threshold than the avoidance mass of its limit. -/
theorem eventually_brownianSoftNearestLowerAcceptance_ge_of_tendsto
    {m : ℕ} {σ κ : ℝ} (hκ : 0 < κ) {T : ℝ≥0} (hT : 0 < T)
    {c : ℕ → ℝ≥0} (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    {p : ℕ → BrownianCompactOneLowerParameters m T} {p₀ : BrownianCompactOneLowerParameters m T}
    (hp : Tendsto p atTop (𝓝 p₀)) {δ : ℝ≥0∞} (hδ : δ < brownianHardNearestLowerAcceptance m σ hT p₀) :
    ∀ᶠ n in atTop, δ ≤ brownianSoftNearestLowerAcceptance m σ hT
      (scaledPrefactorExponentialBridgeHamiltonian κ (c n)) (p n) := by
  let U := BrownianBridgeFamily (m+1)
  let μ : Measure U := Measure.pi fun _ : Fin (m+1) ↦ brownianPathLaw
  let P := fun i ↦ brownianCompactOneLowerBandParameters m T (p i)
  let P₀ := brownianCompactOneLowerBandParameters m T p₀
  let B := continuousBridgeFamilyReferenceMap (n:=m+1) (l:=1) (u:=0) σ hT
  let F (i : ℕ) (u : U) := B (P i,u)
  let F₀ (u : U) := B (P₀,u)
  let C : Set U := brownianBridgeBandEvent T P₀.2.2.1 P₀.2.2.2
  let V := F₀ ⁻¹' C
  let W (i : ℕ) (u : U) := brownianSoftBridgeTopBlockWeight T
    (scaledPrefactorExponentialBridgeHamiltonian κ (c i)) ((P i).2.2.1,F i u)
  have cB : Continuous B := continuous_continuousBridgeFamilyReferenceMap σ hT
  have hP : Tendsto P atTop (𝓝 P₀) :=
    (continuous_brownianCompactOneLowerBandParameters m T).continuousAt.tendsto.comp hp
  have mF (i : ℕ) : Measurable (F i) := (cB.comp (continuous_const.prodMk continuous_id)).measurable
  have mF₀ : Measurable F₀ := (cB.comp (continuous_const.prodMk continuous_id)).measurable
  have mC : MeasurableSet C := measurableSet_brownianBridgeBandEvent _ _ _
  have mV : MeasurableSet V := mF₀ mC
  have mW (i : ℕ) : Measurable (W i) := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp
    (measurable_const.prodMk (mF i))
  have hDom (i : ℕ) : ∀ᵐ u ∂μ, V.indicator (W i) u ≤ (1:ℝ≥0∞) := ae_of_all _ fun u ↦ by
    by_cases hu : u ∈ V
    · rw [indicator_of_mem hu]
      exact brownianSoftBridgeTopBlockWeight_le_one _ _
        (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _) _
    · rw [indicator_of_notMem hu]
      exact zero_le
  have hConv : ∀ᵐ u ∂μ, Tendsto (fun i ↦ V.indicator (W i) u) atTop (𝓝 (V.indicator 1 u)) :=
    ae_of_all _ fun u ↦ by
      by_cases hu : u ∈ V
      · have hPath : Tendsto (fun i ↦ F i u) atTop (𝓝 (F₀ u)) :=
          (cB.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hP
        have hWall : Tendsto (fun i ↦ (P i).2.2.1 0) atTop (𝓝 (P₀.2.2.1 0)) :=
          ((continuous_apply 0).comp continuous_snd.snd.fst).continuousAt.tendsto.comp hP
        have hLower (q : BrownianBridgeBandParameters (m+1) 1 0) :
            (fun _ : Fin 1 ↦ q.2.2.1 0) = q.2.2.1 :=
          funext fun j ↦ congrArg q.2.2.1 (Subsingleton.elim 0 j)
        have hUpper : (Fin.elim0 : BrownianBridgeFamily 0) = P₀.2.2.2 := funext fun j ↦ j.elim0
        have hStrict : F₀ u ∈ brownianBridgeBandEvent T (fun _ : Fin 1 ↦ P₀.2.2.1 0)
            (Fin.elim0 : BrownianBridgeFamily 0) := by
          rw [hLower,hUpper]
          exact hu
        have h := tendsto_brownianSoftBridgeTopBlockWeight_hard hT hκ hc hPath hWall (fun _ ↦ hStrict)
        rw [indicator_of_mem hStrict,Pi.one_apply] at h
        simpa only [indicator_of_mem hu,Pi.one_apply,hLower,W] using h
      · simp only [indicator_of_notMem hu,tendsto_const_nhds]
  have hLim := tendsto_lintegral_of_dominated_convergence (μ:=μ) (fun _ ↦ (1:ℝ≥0∞))
    (fun i ↦ (mW i).indicator mV) hDom (by simp [μ]) hConv
  have hIntegral : (∫⁻ u, V.indicator (1 : U → ℝ≥0∞) u ∂μ) = μ V := by
    change (∫⁻ u, V.indicator (fun _ ↦ (1:ℝ≥0∞)) u ∂μ) = μ V
    rw [lintegral_indicator_const mV,one_mul]
  rw [hIntegral] at hLim
  have hMass : μ V = brownianHardNearestLowerAcceptance m σ hT p₀ := by
    change μ V = brownianBridgeFamilyReferenceKernel σ hT P₀ C
    rw [brownianBridgeFamilyReferenceKernel_apply]
    exact (Measure.map_apply mF₀ mC).symm
  rw [hMass] at hLim
  filter_upwards [hLim (isOpen_Ioi.mem_nhds hδ)] with n hn
  have hRef : brownianCompactOneLowerReference m σ hT (p n) = μ.map (F n) := by
    rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply]
    rfl
  let w (f : U) := brownianSoftBridgeTopBlockWeight T
    (scaledPrefactorExponentialBridgeHamiltonian κ (c n)) ((P n).2.2.1,f)
  have mw : Measurable w := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp
    (measurable_const.prodMk measurable_id)
  rw [brownianSoftNearestLowerAcceptance_eq,hRef]
  change δ ≤ ∫⁻ f, w f ∂μ.map (F n)
  rw [lintegral_map mw (mF n)]
  change δ < ∫⁻ u, V.indicator (W n) u ∂μ at hn
  exact hn.le.trans (lintegral_mono fun u ↦ indicator_le_self' (fun _ _ ↦ zero_le) u)

/-- A limiting distribution of compatible endpoint vectors and continuous walls
controls the lower tail of the soft acceptance probabilities. -/
theorem exists_eventually_smallSoftAcceptance_le_of_tendsto_parameters
    {m : ℕ} {σ κ : ℝ} (hκ : 0 < κ) {T : ℝ≥0} (hT : 0 < T)
    {c : ℕ → ℝ≥0} (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    {μs : ℕ → ProbabilityMeasure (BrownianCompactOneLowerParameters m T)}
    {μ : ProbabilityMeasure (BrownianCompactOneLowerParameters m T)}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hGood : ∀ᵐ p ∂μ.toMeasure, 0 < brownianHardNearestLowerAcceptance m σ hT p)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, (μs n).toMeasure {p |
      brownianSoftNearestLowerAcceptance m σ hT
        (scaledPrefactorExponentialBridgeHamiltonian κ (c n)) p < δ} ≤ η := by
  let X := BrownianCompactOneLowerParameters m T
  let A (n : ℕ) (p : X) := brownianSoftNearestLowerAcceptance m σ hT
    (scaledPrefactorExponentialBridgeHamiltonian κ (c n)) p
  let d (n : ℕ) := ((↑(n+1) : ℝ≥0∞))⁻¹
  let U (n : ℕ) : Set X := interior {p | ∀ k ≥ n, d n ≤ A k p}
  have hd : Tendsto d atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hdAnti : Antitone d := by
    intro i j hij
    exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.succ_le_succ hij))
  have hU : Monotone U := by
    intro i j hij
    exact interior_mono fun p hp k hkj ↦ (hdAnti hij).trans (hp k (hij.trans hkj))
  have hCover : ∀ᵐ p ∂μ.toMeasure, p ∈ ⋃ n, U n := by
    filter_upwards [hGood] with p hp
    change 0 < brownianHardNearestLowerAcceptance m σ hT p at hp
    have hNear (δ : ℝ≥0∞) (hδ : δ < brownianHardNearestLowerAcceptance m σ hT p) :
        ∀ᶠ q : ℕ × X in atTop ×ˢ 𝓝 p, δ ≤ A q.1 q.2 := by
      by_contra hn
      obtain ⟨q,hq,hqBad⟩ := exists_seq_forall_of_frequently (Filter.not_eventually.mp hn)
      have hq₁ := tendsto_fst.comp hq
      have hq₂ := tendsto_snd.comp hq
      have h := eventually_brownianSoftNearestLowerAcceptance_ge_of_tendsto hκ hT
        (hc.comp hq₁) hq₂ hδ
      obtain ⟨n,hn⟩ := h.exists
      exact hqBad n hn
    obtain ⟨δ,hδ₀,hδ⟩ := exists_between hp
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp (hNear δ hδ)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hP.and (hd (Iio_mem_nhds hδ₀)))
    refine mem_iUnion.mpr ⟨N,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset hQ fun q hq k hk ↦ (hN N le_rfl).2.le.trans (hPQ (hN k hk).1 hq)
  have hCompl : Antitone (fun n ↦ (U n)ᶜ) := fun i j hij ↦ compl_subset_compl.mpr (hU hij)
  have hClosed (n : ℕ) : IsClosed (U n)ᶜ := isOpen_interior.isClosed_compl
  have hNull : μ.toMeasure (⋂ n, (U n)ᶜ) = 0 := by
    rw [← compl_iUnion]
    exact ae_iff.mp hCover
  have hInf : (⨅ n, μ.toMeasure (U n)ᶜ) = 0 := by
    rw [← hCompl.measure_iInter (fun n ↦ (hClosed n).measurableSet.nullMeasurableSet)
      ⟨0,measure_ne_top _ _⟩,hNull]
  have hInfη : (⨅ n, μ.toMeasure (U n)ᶜ) < η := hInf.symm ▸ hη
  obtain ⟨N,hN⟩ := iInf_lt_iff.mp hInfη
  refine ⟨d N,by simp [d],by simp [d],?_⟩
  have hBound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ (hClosed N)
  have hTail := eventually_lt_of_limsup_lt (hBound.trans_lt hN)
  filter_upwards [hTail,eventually_ge_atTop N] with n hn hNN
  apply (measure_mono ?_).trans hn.le
  intro p hp hpU
  exact not_lt_of_ge (interior_subset hpU n hNN) hp

end HalfSpaceKPZ
