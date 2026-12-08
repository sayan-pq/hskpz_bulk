import SixVertexJams.BridgeInteriorTightness
import SixVertexJams.BridgeLimitComparison

/-!
# Strict interior order in every coalescing path limit
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section

open SixVertexJams.Brownian

private theorem ae_cutStrictlyOrdered_of_weak {n : ℕ} (a₀ a₁ b₀ b₁ : ℕ)
    (hab : rationalBridgeTime a₀ a₁ < rationalBridgeTime b₀ b₁)
    {xs ys : ℕ → strictChamber n} {x y : closedChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val))
    {μ : ProbabilityMeasure (BridgeFamily n)}
    (hμ : Tendsto (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) atTop (𝓝 μ)) :
    ∀ᵐ p ∂(μ : Measure (BridgeFamily n)),
      bridgeFamilyInterior (rationalBridgeTime a₀ a₁) (rationalBridgeTime b₀ b₁) hab.le p ∈
        strictlyOrderedBridges n := by
  let a := rationalBridgeTime a₀ a₁
  let b := rationalBridgeTime b₀ b₁
  let I := @bridgeFamilyInterior n a b hab.le
  let A := strictlyOrderedBridges n
  have hI := continuous_bridgeFamilyInterior (n := n) a b hab.le
  apply ae_iff.mpr
  change (μ : Measure (BridgeFamily n)) (I ⁻¹' Aᶜ) = 0
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let r : ℝ≥0∞ := (min ε 1 : ℝ≥0) / 3
  have hr : 0 < r := ENNReal.div_pos (ENNReal.coe_pos.mpr (lt_min hε zero_lt_one)).ne' (by norm_num)
  have hr₁ : r ≤ 1 := by
    unfold r
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    exact (ENNReal.coe_le_coe.mpr (min_le_right _ _)).trans (by norm_num)
  obtain ⟨C, hC, hCs, hEv⟩ := exists_eventually_compact_ordered_interiorCut a₀ a₁ b₀ b₁ hab hx hy hr hr₁
  have hOpen : IsOpen (I ⁻¹' Cᶜ) := hC.isClosed.isOpen_compl.preimage hI
  have hPort := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hOpen
  have hFreq : ∃ᶠ k in atTop, (nonintersectingUnitBridgeLaw (xs k) (ys k) : Measure (BridgeFamily n))
      (I ⁻¹' Cᶜ) ≤ r + r + r := hEv.frequently
  have hR : r + r + r ≤ (ε : ℝ≥0∞) := by
    have he : r + r + r = r * 3 := by
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one]
    rw [he]
    unfold r
    rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    exact ENNReal.coe_le_coe.mpr (min_le_left _ _)
  exact (measure_mono (preimage_mono (compl_subset_compl.mpr hCs))).trans
    (hPort.trans ((liminf_le_of_frequently_le' hFreq).trans (by simpa only [bot_eq_zero, zero_add] using hR)))

/-- Every weak path limit with coalesced endpoints is strictly ordered
throughout the open time interval. -/
theorem ae_strictInterior_of_closedBridgeLimit {n : ℕ}
    {xs ys : ℕ → strictChamber n} {x y : closedChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val))
    {μ : ProbabilityMeasure (BridgeFamily n)}
    (hμ : Tendsto (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) atTop (𝓝 μ)) :
    ∀ᵐ p ∂(μ : Measure (BridgeFamily n)), ∀ t : UnitTime,
      unitTimeZero < t → t < unitTimeOne → StrictMono (fun i => p i t) := by
  have hAll : ∀ᵐ p ∂(μ : Measure (BridgeFamily n)), ∀ q r : ℕ × ℕ,
      ∀ h : rationalBridgeTime q.1 q.2 < rationalBridgeTime r.1 r.2,
      bridgeFamilyInterior (rationalBridgeTime q.1 q.2) (rationalBridgeTime r.1 r.2) h.le p ∈
        strictlyOrderedBridges n := by
    apply ae_all_iff.mpr
    intro q
    apply ae_all_iff.mpr
    intro r
    by_cases h : rationalBridgeTime q.1 q.2 < rationalBridgeTime r.1 r.2
    · filter_upwards [ae_cutStrictlyOrdered_of_weak q.1 q.2 r.1 r.2 h hx hy hμ] with p hp
      exact fun _ => hp
    · exact ae_of_all _ fun p hp => (h hp).elim
  filter_upwards [hAll] with p hp
  intro t ht₀ ht₁
  obtain ⟨q, hq⟩ := denseRange_rationalBridgeTimes.exists_mem_open (s := Ioo unitTimeZero t) isOpen_Ioo
    (nonempty_Ioo.mpr ht₀)
  obtain ⟨r, hr⟩ := denseRange_rationalBridgeTimes.exists_mem_open (s := Ioo t unitTimeOne) isOpen_Ioo
    (nonempty_Ioo.mpr ht₁)
  have h := hq.2.trans hr.1
  obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq _ _ t h hq.2.le hr.1.le
  have hS := hp q r h s
  simpa only [bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply, hs] using hS

theorem nonintersectingUnitBridgeMeasure_endpoints_ae {n : ℕ} (x y : Fin n → ℝ) :
    ∀ᵐ p ∂nonintersectingUnitBridgeMeasure x y,
      observeBridgeFamily unitTimeZero p = x ∧ observeBridgeFamily unitTimeOne p = y := by
  unfold nonintersectingUnitBridgeMeasure
  exact Measure.ae_smul_measure (ae_restrict_of_ae (independentUnitBridges_endpoints_ae x y)) _

/-- Weak coalescing limits stay pinned at the specified closed-chamber endpoints. -/
theorem ae_endpoints_of_closedBridgeLimit {n : ℕ}
    {xs ys : ℕ → strictChamber n} {x y : closedChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val))
    {μ : ProbabilityMeasure (BridgeFamily n)}
    (hμ : Tendsto (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) atTop (𝓝 μ)) :
    ∀ᵐ p ∂(μ : Measure (BridgeFamily n)),
      observeBridgeFamily unitTimeZero p = x.val ∧ observeBridgeFamily unitTimeOne p = y.val := by
  let fs := @observeBridgeFamily n unitTimeZero
  let ft := @observeBridgeFamily n unitTimeOne
  have hfs : Continuous fs := continuous_observeBridgeFamily _
  have hft : Continuous ft := continuous_observeBridgeFamily _
  let ν (k : ℕ) := nonintersectingUnitBridgeLaw (xs k) (ys k)
  have hM (k : ℕ) : (ν k).map fs = diracProba (xs k).val ∧
      (ν k).map ft = diracProba (ys k).val := by
    have hP := nonintersectingUnitBridgeMeasure_endpoints_ae (xs k).val (ys k).val
    constructor
    · apply Subtype.ext
      change (ν k : Measure (BridgeFamily n)).map fs = Measure.dirac (xs k).val
      have he : fs =ᵐ[(ν k : Measure (BridgeFamily n))] fun _ => (xs k).val :=
        hP.mono fun _ hp => hp.1
      rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]
    · apply Subtype.ext
      change (ν k : Measure (BridgeFamily n)).map ft = Measure.dirac (ys k).val
      have he : ft =ᵐ[(ν k : Measure (BridgeFamily n))] fun _ => (ys k).val :=
        hP.mono fun _ hp => hp.2
      rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]
  have hX := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hμ hfs
  have hY := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hμ hft
  have hXEq := tendsto_nhds_unique hX (((continuous_diracProba.tendsto _).comp hx).congr fun k => (hM k).1.symm)
  have hYEq := tendsto_nhds_unique hY (((continuous_diracProba.tendsto _).comp hy).congr fun k => (hM k).2.symm)
  have hXMap : (μ : Measure (BridgeFamily n)).map fs = Measure.dirac x.val := congrArg Subtype.val hXEq
  have hYMap : (μ : Measure (BridgeFamily n)).map ft = Measure.dirac y.val := congrArg Subtype.val hYEq
  have hA : ∀ᵐ p ∂(μ : Measure (BridgeFamily n)), fs p = x.val := by
    have he : ∀ᵐ z ∂((μ : Measure (BridgeFamily n)).map fs), z ∈ ({x.val} : Set (Fin n → ℝ)) := by
      rw [hXMap, ae_dirac_eq]
      simp
    exact (ae_map_iff hfs.measurable.aemeasurable (measurableSet_singleton x.val)).mp he
  have hB : ∀ᵐ p ∂(μ : Measure (BridgeFamily n)), ft p = y.val := by
    have he : ∀ᵐ z ∂((μ : Measure (BridgeFamily n)).map ft), z ∈ ({y.val} : Set (Fin n → ℝ)) := by
      rw [hYMap, ae_dirac_eq]
      simp
    exact (ae_map_iff hft.measurable.aemeasurable (measurableSet_singleton y.val)).mp he
  exact hA.and hB

end

end SixVertexJams.Dyson
