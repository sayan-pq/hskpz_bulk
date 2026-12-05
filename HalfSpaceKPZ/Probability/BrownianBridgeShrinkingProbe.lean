module

public import HalfSpaceKPZ.Probability.BrownianBridgeBarrierAssociation
import Mathlib.Topology.Algebra.Order.Field

/-! # Short bridge windows identify the value of a lower barrier -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

theorem tendsto_bridgeProbe_exp {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n)
    (hSmall : Tendsto T atTop (𝓝 0)) {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    Tendsto (fun n ↦ ENNReal.ofReal (exp (-c/(σ^2*(T n:ℝ))))) atTop (𝓝 0) := by
  have hPos (n) : 0 < σ^2*(T n:ℝ) := by have := hT n; positivity
  have h0 : Tendsto (fun n ↦ σ^2*(T n:ℝ)) atTop (𝓝 0) := by
    simpa using (NNReal.continuous_coe.continuousAt.tendsto.comp hSmall).const_mul (σ^2)
  have hNear : Tendsto (fun n ↦ σ^2*(T n:ℝ)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall hPos⟩
  have hInv := tendsto_inv_nhdsGT_zero.comp hNear
  have hGain := hInv.const_mul_atTop hc
  have hExp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hGain))
  rw [ENNReal.ofReal_zero] at hExp
  simpa only [Function.comp_def, neg_mul, div_eq_mul_inv] using hExp

/-- With distinct limiting wall and endpoint heights, the free bridge stays above the wall with probability tending to one. -/
theorem tendsto_bridgeAvoidsLower_one {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n)
    (hSmall : Tendsto T atTop (𝓝 0)) {σ : ℝ} (hσ : 0 < σ)
    {x y : ℕ → ℝ} {m ℓ : ℝ} (hx : Tendsto x atTop (𝓝 m)) (hy : Tendsto y atTop (𝓝 m))
    (hGap : ℓ < m) {lower : ℕ → C(ℝ≥0,ℝ)}
    (hlower : ∀ q > ℓ, ∀ᶠ n in atTop, ∀ u ≤ T n, lower n u ≤ q) :
    Tendsto (fun n ↦ brownianPathLaw (brownianBridgeCrossesLower σ (T n) (x n) (y n) (lower n))ᶜ)
      atTop (𝓝 1) := by
  obtain ⟨q, hqℓ, hqm⟩ := exists_between hGap
  obtain ⟨z, hzq, hzm⟩ := exists_between hqm
  have hBound := tendsto_bridgeProbe_exp hT hSmall hσ (c := 2*(z-q)^2) (by positivity)
  have hCross : Tendsto (fun n ↦
      brownianPathLaw (brownianBridgeCrossesLower σ (T n) (x n) (y n) (lower n))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (Eventually.of_forall fun _ ↦ zero_le)
    filter_upwards [hlower q hqℓ, hx.eventually_const_lt hzm, hy.eventually_const_lt hzm] with n hn hxn hyn
    have hMono := brownianBridgeCrossesLower_mono σ (T n) (x n) (y n)
      (upper := ContinuousMap.const _ q) hn
    apply (measure_mono (μ := brownianPathLaw) hMono).trans
    change brownianPathLaw (brownianBridgeDip σ (T n) (x n) (y n) q) ≤ _
    rw [measure_brownianBridgeDip hσ (hT n) (hzq.trans hxn) (hzq.trans hyn)]
    apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr _)
    have hp : (z-q)^2 ≤ (x n-q)*(y n-q) := by
      rw [pow_two]
      exact mul_le_mul (sub_le_sub_right hxn.le q) (sub_le_sub_right hyn.le q)
        (sub_nonneg.mpr hzq.le) (sub_nonneg.mpr (hzq.trans hxn).le)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hCompl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hCross (by simp)
  simp only [tsub_zero] at hCompl
  convert hCompl using 1
  funext n
  rw [measure_compl (measurableSet_brownianBridgeCrossesLower ..) (measure_ne_top _ _), measure_univ]

/-- Given a rare dip, weak avoidance converges to the threshold test for the limiting wall. -/
theorem tendsto_bridgeAvoidsLower_cond_dip {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n)
    (hSmall : Tendsto T atTop (𝓝 0)) {σ : ℝ} (hσ : 0 < σ)
    {x y : ℕ → ℝ} {m ℓ r : ℝ} (hx : Tendsto x atTop (𝓝 m)) (hy : Tendsto y atTop (𝓝 m))
    (hr : r < m) (hne : ℓ ≠ r) {lower : ℕ → C(ℝ≥0,ℝ)}
    (hlower : ∀ q > ℓ, ∀ᶠ n in atTop, ∀ u ≤ T n, lower n u ≤ q)
    (hupper : ∀ q < ℓ, ∀ᶠ n in atTop, ∀ u ≤ T n, q ≤ lower n u) :
    Tendsto (fun n ↦ brownianPathLaw[
      (brownianBridgeCrossesLower σ (T n) (x n) (y n) (lower n))ᶜ |
        brownianBridgeDip σ (T n) (x n) (y n) r]) atTop (𝓝 (if ℓ < r then 1 else 0)) := by
  let μ := brownianPathLaw
  let D (n) := brownianBridgeDip σ (T n) (x n) (y n) r
  let C (n) := brownianBridgeCrossesLower σ (T n) (x n) (y n) (lower n)
  have mC (n) : MeasurableSet (C n) := measurableSet_brownianBridgeCrossesLower ..
  change Tendsto (fun n ↦ μ[(C n)ᶜ | D n]) _ _
  by_cases hlr : ℓ < r
  · obtain ⟨q, hqℓ, hqr⟩ := exists_between hlr
    have hBound := tendsto_bridgeProbe_exp hT hSmall hσ (c := 2*(r-q)^2) (by positivity)
    have hc : Tendsto (fun n ↦ μ[C n | D n]) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
        (Eventually.of_forall fun _ ↦ zero_le)
      filter_upwards [hlower q hqℓ, hx.eventually_const_lt hr, hy.eventually_const_lt hr] with n hn hxn hyn
      simpa only [neg_mul] using cond_brownianBridgeCrossesLower_le_of_le hσ (hT n) hxn hyn hqr hn
    rw [ite_eq_left hlr]
    have hCompl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hc (by simp)
    simp only [tsub_zero] at hCompl
    refine hCompl.congr' ?_
    filter_upwards [hx.eventually_const_lt hr, hy.eventually_const_lt hr] with n hxn hyn
    have hDpos : μ (D n) ≠ 0 := by
      change brownianPathLaw (brownianBridgeDip σ (T n) (x n) (y n) r) ≠ 0
      rw [measure_brownianBridgeDip hσ (hT n) hxn hyn]
      exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    let _ := cond_isProbabilityMeasure hDpos
    rw [measure_compl (mC n) (measure_ne_top _ _), measure_univ]
  · rw [ite_eq_right hlr]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hupper r (lt_of_le_of_ne (le_of_not_gt hlr) hne.symm)] with n hn
    exact (cond_brownianBridgeAvoidsLower_eq_zero_of_le hn).symm

/-- The avoided bridge's probe probability divided by the free probe probability
converges to the lower-wall threshold indicator. -/
theorem tendsto_brownianBridgeNormalizedDip {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n)
    (hSmall : Tendsto T atTop (𝓝 0)) {σ : ℝ} (hσ : 0 < σ)
    {x y : ℕ → ℝ} {m ℓ r : ℝ} (hx : Tendsto x atTop (𝓝 m)) (hy : Tendsto y atTop (𝓝 m))
    (hGap : ℓ < m) (hr : r < m) (hne : ℓ ≠ r) {lower : ℕ → C(ℝ≥0,ℝ)}
    (hlower : ∀ q > ℓ, ∀ᶠ n in atTop, ∀ u ≤ T n, lower n u ≤ q)
    (hupper : ∀ q < ℓ, ∀ᶠ n in atTop, ∀ u ≤ T n, q ≤ lower n u) :
    Tendsto (fun n ↦
      brownianPathLaw[brownianBridgeDip σ (T n) (x n) (y n) r |
        (brownianBridgeCrossesLower σ (T n) (x n) (y n) (lower n))ᶜ] /
          brownianPathLaw (brownianBridgeDip σ (T n) (x n) (y n) r))
      atTop (𝓝 (if ℓ < r then 1 else 0)) := by
  let μ := brownianPathLaw
  let D (n) := brownianBridgeDip σ (T n) (x n) (y n) r
  let C (n) := brownianBridgeCrossesLower σ (T n) (x n) (y n) (lower n)
  have mD (n) : MeasurableSet (D n) := measurableSet_brownianBridgeDip ..
  have mC (n) : MeasurableSet (C n) := measurableSet_brownianBridgeCrossesLower ..
  have hNorm := tendsto_bridgeAvoidsLower_one hT hSmall hσ hx hy hGap hlower
  change Tendsto (fun n ↦ μ[D n | (C n)ᶜ] / μ (D n)) _ _
  have hEq (n : ℕ) :
      μ[D n | (C n)ᶜ] / μ (D n) = μ[(C n)ᶜ | D n] / μ ((C n)ᶜ) := by
    rw [cond_apply (mC n).compl, cond_apply (mD n), inter_comm (D n), div_eq_mul_inv, div_eq_mul_inv]
    rw [mul_assoc, mul_assoc, mul_comm (μ ((C n)ᶜ ∩ D n)) (μ (D n))⁻¹,
      mul_comm (μ ((C n)ᶜ ∩ D n)) (μ ((C n)ᶜ))⁻¹, mul_left_comm]
  simp_rw [hEq]
  have hCond := tendsto_bridgeAvoidsLower_cond_dip hT hSmall hσ hx hy hr hne hlower hupper
  simpa only [div_one] using ENNReal.Tendsto.div hCond (Or.inr one_ne_zero) hNorm (Or.inl ENNReal.one_ne_top)

end HalfSpaceKPZ
