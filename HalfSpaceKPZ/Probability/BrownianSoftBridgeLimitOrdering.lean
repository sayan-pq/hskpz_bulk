module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeLimitSeparation

/-! # Ordering of soft Gibbs limits with conditional acceptance control -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- An adjacent crossing by a fixed margin on a compact subinterval. -/
@[expose] def brownianBridgeCompactCrossingInterval {m : ℕ} (T : ℝ≥0) (j : Fin m) (a b e : ℝ) :
    Set (Fin (m+1) → C(Iic T,ℝ)) :=
  {f | ∀ s : Iic T, (s.val:ℝ) ∈ Icc a b → e < f j.succ s-f j.castSucc s}

theorem isOpen_brownianBridgeCompactCrossingInterval {m : ℕ} (T : ℝ≥0) (j : Fin m) (a b e : ℝ) :
    IsOpen (brownianBridgeCompactCrossingInterval T j a b e) := by
  let G (f : Fin (m+1) → C(Iic T,ℝ)) := f j.succ-f j.castSucc
  let K := {s : Iic T | (s.val:ℝ) ∈ Icc a b}
  let _ : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T)))
  have hK : IsCompact K := ((isClosed_Icc (a := a) (b := b)).preimage
    (NNReal.continuous_coe.comp continuous_subtypeVal)).isCompact
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (Y := ℝ) hK (isOpen_Ioi (a := e))).preimage
    (show Continuous G from (continuous_apply j.succ).sub (continuous_apply j.castSucc))
  convert h using 1
  ext f
  change (∀ s : Iic T, (s.val:ℝ) ∈ Icc a b → e < f j.succ s-f j.castSucc s) ↔
    ∀ s : Iic T, s ∈ K → e < G f s
  rfl

theorem brownianSoftBridgeTopBlockWeight_le_of_crossingInterval {m : ℕ} {T : ℝ≥0}
    (j : Fin m) {a b e κ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ (T:ℝ)) (hκ : 0 ≤ κ)
    (c : ℝ≥0) (lower : BrownianBridgeFamily 1) (f : BrownianBridgeFamily (m+1))
    (hCross : brownianBridgeWindowRestrict T f ∈ brownianBridgeCompactCrossingInterval T j a b e) :
    brownianSoftBridgeTopBlockWeight T (scaledPrefactorExponentialBridgeHamiltonian κ c) (lower,f) ≤
      ENNReal.ofReal (exp (-((b-a)*(κ*((c:ℝ)^2*exp ((c:ℝ)*e)))))) := by
  classical
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  let A (k : Fin m) := brownianSoftBridgeInteraction T H (f k.castSucc) (f k.succ)
  let L := brownianSoftBridgeInteraction T H (f (Fin.last m)) (lower 0)
  have hA (k : Fin m) : A k ≤ 1 := brownianSoftBridgeInteraction_le_one _ _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _) _ _
  have hL : L ≤ 1 := brownianSoftBridgeInteraction_le_one _ _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _) _ _
  change (∏ k : Fin m, A k)*L ≤ _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),mul_comm _ (A j),mul_assoc]
  refine (mul_le_of_le_one_right' (mul_le_one' (Finset.prod_le_one fun k _ ↦ hA k) hL)).trans ?_
  unfold A brownianSoftBridgeInteraction bridgeSoftWeight
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  apply neg_le_neg
  let G (x : ℝ) := H (f j.succ x.toNNReal-f j.castSucc x.toNNReal)
  let q := κ*((c:ℝ)^2*exp ((c:ℝ)*e))
  have hG : Continuous G := by unfold G; fun_prop
  have hIn : Icc a b ⊆ Icc (0:ℝ) (T:ℝ) := fun _ hx ↦ ⟨ha.trans hx.1,hx.2.trans hb⟩
  change (b-a)*q ≤ ∫ x in Icc (0:ℝ) (T:ℝ), G x
  calc
    _ = ∫ _ in Icc a b, q := by rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul]
    _ ≤ ∫ x in Icc a b, G x := by
      apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hG.integrableOn_Icc measurableSet_Icc
      intro x hx
      have hz : x.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 (hx.2.trans hb)
      have ht := hCross ⟨x.toNNReal,hz⟩ (by rwa [Real.coe_toNNReal _ (ha.trans hx.1)])
      change e < f j.succ x.toNNReal-f j.castSucc x.toNNReal at ht
      change κ*((c:ℝ)^2*exp ((c:ℝ)*e)) ≤ κ*((c:ℝ)^2*exp ((c:ℝ)*(f j.succ x.toNNReal-f j.castSucc x.toNNReal)))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le c.property)) (sq_nonneg _)) hκ
    _ ≤ _ := setIntegral_mono_set hG.integrableOn_Icc
      (ae_of_all _ fun _ ↦ scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _) (Eventually.of_forall hIn)

/-- Conditional acceptance control excludes every fixed interior crossing
interval in the weak large-scale limit. -/
theorem measure_crossingInterval_eq_zero_of_tendsto_softNearestLower {m : ℕ} {σ κ : ℝ} (hκ : 0 < κ)
    {T : ℝ≥0} (hT : 0 < T) {c : ℕ → ℝ≥0} (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    (ν : ℕ → ProbabilityMeasure (BrownianCompactOneLowerParameters m T))
    {lim : ProbabilityMeasure (Fin (m+1) → C(Iic T,ℝ))}
    {ls : ℕ → ProbabilityMeasure (Fin (m+1) → C(Iic T,ℝ))} (hLim : Tendsto ls atTop (𝓝 lim))
    (hLaw : ∀ᶠ n in atTop, (ls n).toMeasure =
      ((ν n).toMeasure.compProd (brownianSoftNearestLowerCompactKernel m σ hT
        (scaledPrefactorExponentialBridgeHamiltonian κ (c n)))).map Prod.snd)
    (hAcceptance : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ n in atTop,
      (ν n).toMeasure {p | brownianSoftNearestLowerAcceptance m σ hT
        (scaledPrefactorExponentialBridgeHamiltonian κ (c n)) p < δ} ≤ η)
    (j : Fin m) {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ (T:ℝ)) (he : 0 < e) :
    lim.toMeasure (brownianBridgeCompactCrossingInterval T j a b e) = 0 := by
  let V := brownianBridgeCompactCrossingInterval T j a b e
  have hV : IsOpen V := isOpen_brownianBridgeCompactCrossingInterval _ _ _ _ _
  let B (n : ℕ) := ENNReal.ofReal (exp (-((b-a)*(κ*((c n:ℝ)^2*exp ((c n:ℝ)*e))))))
  have hB : Tendsto B atTop (𝓝 0) := by
    have hExp := tendsto_exp_atTop.comp ((tendsto_mul_const_atTop_of_pos he).2 hc)
    have hPow : Tendsto (fun n ↦ (c n:ℝ)^2) atTop atTop := (tendsto_pow_atTop (by decide)).comp hc
    have hG := (((hPow.atTop_mul_atTop₀ hExp).const_mul_atTop hκ).const_mul_atTop (sub_pos.mpr hab))
    have hF := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hG)
    simpa only [B,Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hF
  refine le_antisymm ?_ zero_le
  apply le_of_forall_pos_le_add
  intro η hη
  have hHalf : 0 < η/2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ,hδ,hZ⟩ := hAcceptance (η/2) hHalf
  have hS := ENNReal.Tendsto.const_mul (a := δ⁻¹) hB (Or.inr (ENNReal.inv_ne_top.mpr hδ))
  have hS' : Tendsto (fun n ↦ δ⁻¹*B n) atTop (𝓝 0) := by simpa only [mul_zero] using hS
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLim hV).trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hLaw,hZ,hS'.eventually_le_const hHalf] with n hn hZn hSn
  rw [hn]
  have h := measure_compProd_brownianSoftNearestLowerCompactKernel_le_of_weight_le (σ := σ) hT
    (scaledPrefactorExponentialBridgeHamiltonian κ (c n)) (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _)
    (ν n).toMeasure hV.measurableSet (δ := δ) (B := B n) (fun p f hf ↦
      brownianSoftBridgeTopBlockWeight_le_of_crossingInterval j ha hab hb hκ.le _ _ f hf)
  exact h.trans ((add_le_add hZn hSn).trans_eq (by rw [ENNReal.add_halves,zero_add]))

/-- Zero mass for crossings of compact subintervals implies weak ordering
at every fixed interior time, by shrinking a countable sequence of windows. -/
theorem ae_at_interior_weakAnti_of_measure_crossingInterval_eq_zero {m : ℕ} {T s : ℝ≥0}
    (hs : 0 < s) (hsT : s < T) (μ : Measure (Fin (m+1) → C(Iic T,ℝ)))
    (hZero : ∀ (j : Fin m) (a b e : ℝ), 0 ≤ a → a < b → b ≤ (T:ℝ) → 0 < e →
      μ (brownianBridgeCompactCrossingInterval T j a b e) = 0) :
    ∀ᵐ f ∂μ, Antitone (fun i ↦ f i ⟨s,hsT.le⟩) := by
  let q : Iic T := ⟨s,hsT.le⟩
  let d := min (s:ℝ) ((T:ℝ)-(s:ℝ))
  have hS : 0 < (s:ℝ) := hs
  have hST : (s:ℝ) < (T:ℝ) := hsT
  have hd : 0 < d := lt_min hS (sub_pos.mpr hST)
  let r (n : ℕ) := d/((n:ℝ)+1)
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := div_pos hd (by positivity)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have hRate : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hR : Tendsto r atTop (𝓝 0) := hRate.const_div_atTop d
  have hE : Tendsto e atTop (𝓝 0) := hRate.const_div_atTop 1
  have hAdjacent (j : Fin m) : ∀ᵐ f ∂μ, f j.succ q ≤ f j.castSucc q := by
    let A (n : ℕ) := brownianBridgeCompactCrossingInterval T j ((s:ℝ)-r n) ((s:ℝ)+r n) (e n)
    have hA (n : ℕ) : μ (A n) = 0 := by
      have hBound : r n ≤ d := div_le_self hd.le (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      apply hZero
      · exact sub_nonneg.mpr (hBound.trans (min_le_left _ _))
      · linarith only [hr n]
      · have h := hBound.trans (min_le_right (s:ℝ) ((T:ℝ)-(s:ℝ)))
        linarith only [h]
      · exact he n
    have hCov : {f : Fin (m+1) → C(Iic T,ℝ) | f j.castSucc q < f j.succ q} ⊆ ⋃ n, A n := by
      intro f hf
      let G (u : Iic T) := f j.succ u-f j.castSucc u
      have cG : Continuous G := (f j.succ).continuous.sub (f j.castSucc).continuous
      have hG : 0 < G q := sub_pos.mpr hf
      have hU := isOpen_lt (f := fun _ : Iic T ↦ G q/2) continuous_const cG
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (half_lt_self hG))
      obtain ⟨n,hnr,hne⟩ := ((hR.eventually_lt_const hδ).and (hE.eventually_lt_const (half_pos hG))).exists
      refine mem_iUnion.mpr ⟨n,?_⟩
      intro u hu
      have hD : dist u q = |(u.val:ℝ)-(s:ℝ)| := Real.dist_eq _ _
      have hLt : dist u q < δ := by
        rw [hD]
        apply (abs_le.mpr ⟨?_,?_⟩).trans_lt hnr
        · linarith only [hu.1]
        · linarith only [hu.2]
      exact hne.trans (hBall (Metric.mem_ball.mpr hLt))
    have hBad : μ {f : Fin (m+1) → C(Iic T,ℝ) | f j.castSucc q < f j.succ q} = 0 :=
      measure_mono_null hCov (measure_iUnion_null hA)
    rwa [ae_iff,show {f : Fin (m+1) → C(Iic T,ℝ) | ¬ f j.succ q ≤ f j.castSucc q} =
      {f | f j.castSucc q < f j.succ q} by ext f; simp only [mem_ofPred_eq,not_le]]
  filter_upwards [ae_all_iff.mpr hAdjacent] with f hf
  exact Fin.antitone_iff_succ_le.mpr hf

/-- A single lower-tail condition for the exact acceptance supplies both
order and strict endpoint separation at deterministic interior cuts of
any subsequential weak limit of the scaled soft Gibbs redraws. -/
theorem ae_strictAnti_at_interior_of_tendsto_softNearestLower {m : ℕ} {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {T s : ℝ≥0} (hs : 0 < s) (hsT : s < T) {c : ℕ → ℝ≥0}
    (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    (ν : ℕ → ProbabilityMeasure (BrownianCompactOneLowerParameters m T))
    {lim : ProbabilityMeasure (Fin (m+1) → C(Iic T,ℝ))}
    {ls : ℕ → ProbabilityMeasure (Fin (m+1) → C(Iic T,ℝ))} (hLim : Tendsto ls atTop (𝓝 lim))
    (hLaw : ∀ᶠ n in atTop, (ls n).toMeasure =
      ((ν n).toMeasure.compProd (brownianSoftNearestLowerCompactKernel m σ (hs.trans hsT)
        (scaledPrefactorExponentialBridgeHamiltonian κ (c n)))).map Prod.snd)
    (hAcceptance : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ n in atTop,
      (ν n).toMeasure {p | brownianSoftNearestLowerAcceptance m σ (hs.trans hsT)
        (scaledPrefactorExponentialBridgeHamiltonian κ (c n)) p < δ} ≤ η) :
    ∀ᵐ f ∂lim.toMeasure, StrictAnti (fun i ↦ f i ⟨s,hsT.le⟩) := by
  have hW := ae_at_interior_weakAnti_of_measure_crossingInterval_eq_zero hs hsT lim.toMeasure
    (fun j a b e ha hab hb he ↦ measure_crossingInterval_eq_zero_of_tendsto_softNearestLower hκ
      (hs.trans hsT) hc ν hLim hLaw hAcceptance j ha hab hb he)
  have hA (j : Fin m) : ∀ᵐ f ∂lim.toMeasure, f j.succ ⟨s,hsT.le⟩ ≠ f j.castSucc ⟨s,hsT.le⟩ := by
    rw [ae_iff]
    simpa only [not_not] using measure_gap_eq_zero_of_tendsto_softNearestLower_of_acceptance hσ hs hsT
      (fun n ↦ scaledPrefactorExponentialBridgeHamiltonian κ (c n))
      (fun n ↦ scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _) ν hLim hLaw hAcceptance
      (i := j.succ) (j := j.castSucc) j.castSucc_lt_succ.ne'
  filter_upwards [hW,ae_all_iff.mpr hA] with f hw ha
  exact Fin.strictAnti_iff_succ_lt.mpr (fun j ↦ lt_of_le_of_ne (hw j.castSucc_lt_succ.le) (ha j))

end HalfSpaceKPZ
