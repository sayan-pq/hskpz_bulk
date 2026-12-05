module

public import HalfSpaceKPZ.Polymer.BrownianBridgeOrderedBarrierAssociation
public import HalfSpaceKPZ.Probability.BrownianHardRankedProbeKernel

/-! # Uniform bounds and shrinking-window limits for ranked hard Gibbs probes -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The observed bottom-dip probability normalized by mutual-order reference. -/
@[expose] def brownianHardRankedProbeRatio (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) (r : ℝ) : ℝ≥0∞ :=
  brownianHardNearestLowerCompactKernel m σ hT p (brownianCompactBottomDip m T r) /
    brownianMutualOrderCompactKernel m σ hT p.1 (brownianCompactBottomDip m T r)

/-- The ranked conditional ratio is bounded by one at all strict endpoint data. -/
theorem brownianHardRankedProbeRatio_le_one (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ))
    (hx : StrictAnti p.1.1) (hy : StrictAnti p.1.2)
    (h₀ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
    (h₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) (r : ℝ) :
    brownianHardRankedProbeRatio m σ hT p r ≤ 1 := by
  unfold brownianHardRankedProbeRatio
  apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inr one_ne_zero)).mpr
  rw [one_mul,brownianHardNearestLowerCompactKernel_ranked_dip_reference m hσ hT p hx hy h₀ h₁ r,
    brownianMutualOrderCompactKernel_ranked_dip_reference m hσ hT p.1 hx hy r]
  let q := brownianCompactOneLowerBandParameters m T p
  have hL₀ : q.2.2.1 0 0 < q.1 (Fin.last m) := by
    simpa only [q,brownianCompactOneLowerBandParameters,brownianBridgeWindowExtend,
      ContinuousMap.comp_apply,ContinuousMap.coe_mk,min_eq_left (show (0:ℝ≥0) ≤ T from zero_le)] using h₀
  have hL₁ : q.2.2.1 0 T < q.2.1 (Fin.last m) := by
    simpa only [q,brownianCompactOneLowerBandParameters,brownianBridgeWindowExtend,
      ContinuousMap.comp_apply,ContinuousMap.coe_mk,min_self] using h₁
  have h := cond_brownianBridgeLowestDip_le_of_lower_wall hσ hT q hx hy hL₀ hL₁ r
  have hEq : brownianBridgeFamilyReferenceKernel σ hT q =
      brownianBridgeFamilyReferenceKernel σ hT
        ((p.1.1,p.1.2,Fin.elim0,Fin.elim0) : BrownianBridgeBandParameters (m+1) 0 0) := by
    rw [brownianBridgeFamilyReferenceKernel_apply,brownianBridgeFamilyReferenceKernel_apply]
    rfl
  dsimp only at h ⊢
  let D : Set (BrownianBridgeFamily (m+1)) := {f | ∃ t ≤ T, f (Fin.last m) t < r}
  let O := brownianBridgeBandEvent (n := m+1) T
    (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0)
  exact h.trans_eq (congrArg (fun (law : Measure (BrownianBridgeFamily (m+1))) ↦ law[D | O]) hEq)

/-- With a threshold below the limiting bottom endpoint, the normalized
ranked bridge dip converges to the strict lower-wall threshold test. -/
theorem tendsto_brownianHardRankedProbeRatio_of_lt {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n) (hSmall : Tendsto T atTop (𝓝 0))
    (p : ∀ n, BrownianBridgeEndpointPair (m+1) × C(Iic (T n),ℝ))
    {z : Fin (m+1) → ℝ} (hz : StrictAnti z)
    (hx : ∀ i, Tendsto (fun n ↦ (p n).1.1 i) atTop (𝓝 (z i)))
    (hy : ∀ i, Tendsto (fun n ↦ (p n).1.2 i) atTop (𝓝 (z i)))
    (hxO : ∀ n, StrictAnti (p n).1.1) (hyO : ∀ n, StrictAnti (p n).1.2)
    (hxL : ∀ n, (p n).2 ⟨0,mem_Iic.mpr zero_le⟩ < (p n).1.1 (Fin.last m))
    (hyL : ∀ n, (p n).2 ⟨T n,le_rfl⟩ < (p n).1.2 (Fin.last m))
    {ℓ r : ℝ} (hGap : ℓ < z (Fin.last m)) (hr : r < z (Fin.last m)) (hne : ℓ ≠ r)
    (hlower : ∀ q > ℓ, ∀ᶠ n in atTop, ∀ u : Iic (T n), (p n).2 u ≤ q)
    (hupper : ∀ q < ℓ, ∀ᶠ n in atTop, ∀ u : Iic (T n), q ≤ (p n).2 u) :
    Tendsto (fun n ↦ brownianHardRankedProbeRatio m σ (hT n) (p n) r) atTop
      (𝓝 (if ℓ < r then 1 else 0)) := by
  let k := Fin.last m
  let L (n) := brownianBridgeWindowExtend (T n) (fun _ : Fin 1 ↦ (p n).2) 0
  have hL (n) (u : ℝ≥0) (hu : u ≤ T n) : L n u = (p n).2 ⟨u,hu⟩ := by
    change (p n).2 ⟨min u (T n),_⟩ = (p n).2 ⟨u,hu⟩
    congr 1
    exact Subtype.ext (min_eq_left hu)
  have hlo (q : ℝ) (hq : ℓ < q) :
      ∀ᶠ n in atTop, ∀ u ≤ T n, L n u ≤ q := by
    filter_upwards [hlower q hq] with n hn u hu
    rw [hL n u hu]
    exact hn ⟨u,hu⟩
  have hup (q : ℝ) (hq : q < ℓ) :
      ∀ᶠ n in atTop, ∀ u ≤ T n, q ≤ L n u := by
    filter_upwards [hupper q hq] with n hn u hu
    rw [hL n u hu]
    exact hn ⟨u,hu⟩
  have hRise (q : ℝ) (hq : z k < q) :
      Tendsto (fun n ↦ brownianPathLaw[
        brownianBridgeRise σ (T n) ((p n).1.1 k) ((p n).1.2 k) q |
        brownianBridgeDip σ (T n) ((p n).1.1 k) ((p n).1.2 k) r]) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_brownianBridgeRise_zero hT hSmall hσ (hx k) (hy k) hq)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦
        cond_brownianBridgeRise_dip_le hσ.le (hT n) _ _ r q)
  have h := tendsto_brownianOrderedNormalizedDip_of_condRise hσ hT hSmall hz hx hy
    hGap hr hne (lower := L) hlo hup hRise
  refine h.congr fun n ↦ ?_
  unfold brownianHardRankedProbeRatio
  dsimp only
  rw [brownianHardNearestLowerCompactKernel_ranked_dip m hσ (hT n) (p n)
    (hxO n) (hyO n) (hxL n) (hyL n) r,
    brownianMutualOrderCompactKernel_ranked_dip m hσ (hT n) (p n).1 (hxO n) (hyO n) r]

/-- The shrinking ranked probe identifies the lower-wall threshold at every
threshold distinct from the limiting wall and bottom endpoint values. -/
theorem tendsto_brownianHardRankedProbeRatio {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n) (hSmall : Tendsto T atTop (𝓝 0))
    (p : ∀ n, BrownianBridgeEndpointPair (m+1) × C(Iic (T n),ℝ))
    {z : Fin (m+1) → ℝ} (hz : StrictAnti z)
    (hx : ∀ i, Tendsto (fun n ↦ (p n).1.1 i) atTop (𝓝 (z i)))
    (hy : ∀ i, Tendsto (fun n ↦ (p n).1.2 i) atTop (𝓝 (z i)))
    (hxO : ∀ n, StrictAnti (p n).1.1) (hyO : ∀ n, StrictAnti (p n).1.2)
    (hxL : ∀ n, (p n).2 ⟨0,mem_Iic.mpr zero_le⟩ < (p n).1.1 (Fin.last m))
    (hyL : ∀ n, (p n).2 ⟨T n,le_rfl⟩ < (p n).1.2 (Fin.last m))
    {ℓ r : ℝ} (hGap : ℓ < z (Fin.last m)) (hr : z (Fin.last m) ≠ r) (hne : ℓ ≠ r)
    (hlower : ∀ q > ℓ, ∀ᶠ n in atTop, ∀ u : Iic (T n), (p n).2 u ≤ q)
    (hupper : ∀ q < ℓ, ∀ᶠ n in atTop, ∀ u : Iic (T n), q ≤ (p n).2 u) :
    Tendsto (fun n ↦ brownianHardRankedProbeRatio m σ (hT n) (p n) r) atTop
      (𝓝 (if ℓ < r then 1 else 0)) := by
  rcases lt_or_gt_of_ne hr with hAbove | hBelow
  · let k := Fin.last m
    let P := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
    let O (n) := brownianReferenceDriversOrdered m σ (T n) (p n).1.1 (p n).1.2
    let L (n) := brownianBridgeWindowExtend (T n) (fun _ : Fin 1 ↦ (p n).2) 0
    let C (n) := (brownianBridgeCrossesLower σ (T n) ((p n).1.1 k) ((p n).1.2 k) (L n))ᶜ
    let A (n) := (fun w : BrownianBridgeFamily (m+1) ↦ w k) ⁻¹' C n
    let B (n) := brownianBridgeDip σ (T n) ((p n).1.1 k) ((p n).1.2 k) r
    let D (n) := (fun w : BrownianBridgeFamily (m+1) ↦ w k) ⁻¹' B n
    have mO (n) : MeasurableSet (O n) := measurableSet_brownianReferenceDriversOrdered ..
    have mC (n) : MeasurableSet (C n) := (measurableSet_brownianBridgeCrossesLower ..).compl
    have mB (n) : MeasurableSet (B n) := measurableSet_brownianBridgeDip ..
    have mA (n) : MeasurableSet (A n) := (mC n).preimage (measurable_pi_apply k)
    have mD (n) : MeasurableSet (D n) := (mB n).preimage (measurable_pi_apply k)
    have hL (q : ℝ) (hq : ℓ < q) : ∀ᶠ n in atTop, ∀ u ≤ T n, L n u ≤ q := by
      filter_upwards [hlower q hq] with n hn u hu
      change (p n).2 ⟨min u (T n),_⟩ ≤ q
      exact hn _
    have hO : Tendsto (fun n ↦ P (O n)) atTop (𝓝 1) :=
      tendsto_brownianProduct_ordered_short hσ hT hSmall hz hx hy
    have hA : Tendsto (fun n ↦ P (A n)) atTop (𝓝 1) :=
      (tendsto_bridgeAvoidsLower_one hT hSmall hσ (hx k) (hy k) hGap hL).congr fun n ↦
        (brownianProduct_eval_preimage k _ (mC n)).symm
    have hOA := tendsto_inter_of_tendsto_measure_one (fun _ ↦ P) O A mO hO hA
    rw [ite_eq_left (hGap.trans hAbove)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hO.eventually_const_lt (zero_lt_one' ℝ≥0∞),
      hOA.eventually_const_lt (zero_lt_one' ℝ≥0∞), (hx k).eventually_lt_const hAbove] with n hn hAn hxn
    have hDn : P (D n) = 1 := by
      rw [show P (D n) = brownianPathLaw (B n) from brownianProduct_eval_preimage k _ (mB n)]
      dsimp only [B]
      rw [measure_brownianBridgeDip_eq_probability hσ (hT n),brownianBridgeDipProbability,ite_eq_right]
      exact fun h ↦ (h.trans_le (min_le_left _ _)).not_ge hxn.le
    symm
    unfold brownianHardRankedProbeRatio
    rw [brownianHardNearestLowerCompactKernel_ranked_dip m hσ (hT n) (p n)
      (hxO n) (hyO n) (hxL n) (hyL n) r,
      brownianMutualOrderCompactKernel_ranked_dip m hσ (hT n) (p n).1 (hxO n) (hyO n) r]
    change P[D n | O n ∩ A n] / P[D n | O n] = 1
    rw [cond_eq_one_of_event_one P ((mO n).inter (mA n)) (mD n) hAn.ne' hDn,
      cond_eq_one_of_event_one P (mO n) (mD n) hn.ne' hDn,div_one]
  · exact tendsto_brownianHardRankedProbeRatio_of_lt hσ hT hSmall p hz hx hy hxO hyO hxL hyL
      hGap hBelow hne hlower hupper

end HalfSpaceKPZ.Polymer
