module

public import HalfSpaceKPZ.Probability.BrownianBridgeLowerProbe
import HalfSpaceKPZ.Probability.BrownianBridgeGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Association of continuous one-sided bridge barrier events -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

private def gridAbove {T : ℝ≥0} (σ : ℝ) (lower : C(ℝ≥0,ℝ)) (n : ℕ) :
    Set (Fin (n+1) → ℝ) :=
  {v | ∀ i, lower (bridgeLeftGrid T n i) ≤ σ * v i}

private theorem measurableSet_gridAbove {T : ℝ≥0} (σ : ℝ) (lower : C(ℝ≥0,ℝ)) (n : ℕ) :
    MeasurableSet (gridAbove (T := T) σ lower n) := by
  rw [show gridAbove (T := T) σ lower n =
    ⋂ i : Fin (n+1), {v | lower (bridgeLeftGrid T n i) ≤ σ * v i} by ext; simp [gridAbove]]
  exact .iInter fun i ↦ by
    have m : Measurable (fun v : Fin (n+1) → ℝ ↦ v i) := measurable_pi_apply i
    exact measurableSet_le measurable_const (m.const_mul σ)

private theorem monotone_indicator_gridAbove {T : ℝ≥0} {σ : ℝ} (hσ : 0 ≤ σ)
    (lower : C(ℝ≥0,ℝ)) (n : ℕ) :
    Monotone ((gridAbove (T := T) σ lower n).indicator (fun _ ↦ (1:ℝ))) := by
  intro v w hvw
  by_cases hv : v ∈ gridAbove (T := T) σ lower n
  · have hw : w ∈ gridAbove (T := T) σ lower n :=
      fun i ↦ (hv i).trans (mul_le_mul_of_nonneg_left (hvw i) hσ)
    simp [hv, hw]
  · simp [indicator_of_notMem hv, indicator_nonneg]

private theorem tendsto_indicator_gridAbove {T : ℝ≥0} (hT : 0 < T)
    (σ x y : ℝ) (lower : C(ℝ≥0,ℝ)) (p : C(ℝ≥0,ℝ)) :
    Tendsto (fun n ↦ (gridAbove (T := T) σ lower n).indicator (fun _ ↦ (1:ℝ))
      (fun i ↦ brownianBridgePath T (x/σ) (y/σ) p (bridgeLeftGrid T n i)))
      atTop (𝓝 ((brownianBridgeCrossesLower σ T x y lower)ᶜ.indicator (fun _ ↦ (1:ℝ)) p)) := by
  let f := scaledBrownianBridgePath σ T x y p
  have hApply (s : ℝ≥0) : f s = σ * brownianBridgePath T (x/σ) (y/σ) p s := by
    simp [f, scaledBrownianBridgePath, smul_eq_mul]
  by_cases hp : p ∈ brownianBridgeCrossesLower σ T x y lower
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hp)]
    obtain ⟨u, hu, huv⟩ := hp
    have hLim := tendsto_bridgeLeftGrid_round hT hu
    have hBad := tendsto_order.1 ((f.continuous.continuousAt.tendsto.comp hLim).sub
      (lower.continuous.continuousAt.tendsto.comp hLim))
    have h0 : f u - lower u < 0 := sub_neg.mpr huv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hBad.2 0 h0] with n hn
    have hNot : (fun i ↦ brownianBridgePath T (x/σ) (y/σ) p (bridgeLeftGrid T n i)) ∉
        gridAbove (T := T) σ lower n := by
      intro h
      let j := bridgeLeftGrid T n (bridgeLeftGridIndex T n u)
      change f j - lower j < 0 at hn
      exact (sub_neg.mp hn).not_ge ((h (bridgeLeftGridIndex T n u)).trans_eq (hApply j).symm)
    rw [indicator_of_notMem hNot]
  · have hMem (n : ℕ) :
        (fun i ↦ brownianBridgePath T (x/σ) (y/σ) p (bridgeLeftGrid T n i)) ∈
          gridAbove (T := T) σ lower n := fun i ↦ by
      have hi : lower (bridgeLeftGrid T n i) ≤ f (bridgeLeftGrid T n i) :=
        le_of_not_gt fun h ↦ hp ⟨_, (bridgeLeftGrid_lt hT n i).le, h⟩
      exact hi.trans_eq (hApply _)
    simp only [indicator_of_mem (mem_compl hp), indicator_of_mem (hMem _)]
    exact tendsto_const_nhds

private theorem tendsto_integral_indicator_unit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (mg : ∀ n, Measurable (g n)) (hg : ∀ n p, g n p ∈ Icc 0 1)
    (hl : ∀ p, Tendsto (fun n ↦ g n p) atTop (𝓝 (f p))) :
    Tendsto (fun n ↦ ∫ p, g n p ∂μ) atTop (𝓝 (∫ p, f p ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ (mg n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall fun p ↦ (Real.norm_of_nonneg (hg n p).1).trans_le (hg n p).2)
    (Eventually.of_forall hl)

/-- Avoidance of two deterministic lower walls is positively correlated under the free bridge law. -/
theorem measure_brownianBridgeAvoidsLower_inter_ge {σ : ℝ} (hσ : 0 ≤ σ)
    {T : ℝ≥0} (hT : 0 < T) (x y : ℝ) (lower other : C(ℝ≥0,ℝ)) :
    let A := (brownianBridgeCrossesLower σ T x y lower)ᶜ
    let B := (brownianBridgeCrossesLower σ T x y other)ᶜ
    brownianPathLaw A * brownianPathLaw B ≤ brownianPathLaw (A ∩ B) := by
  classical
  let A := (brownianBridgeCrossesLower σ T x y lower)ᶜ
  let B := (brownianBridgeCrossesLower σ T x y other)ᶜ
  let V (n : ℕ) (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) :=
    brownianBridgePath T (x/σ) (y/σ) p (bridgeLeftGrid T n i)
  let W (wall : C(ℝ≥0,ℝ)) (n : ℕ) :=
    (gridAbove (T := T) σ wall n).indicator (fun _ ↦ (1:ℝ))
  have mV (n : ℕ) : Measurable (V n) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval _).comp (measurable_brownianBridgePath _ _ _)
  have mW (wall) (n : ℕ) : Measurable (W wall n) :=
    measurable_const.indicator (measurableSet_gridAbove σ wall n)
  have hW (wall) (n : ℕ) (v : Fin (n+1) → ℝ) : W wall n v ∈ Icc 0 1 := by
    by_cases hv : v ∈ gridAbove (T := T) σ wall n <;> simp [W, hv]
  have hGrid (n : ℕ) :
      (∫ p, W lower n (V n p) ∂brownianPathLaw) * (∫ p, W other n (V n p) ∂brownianPathLaw) ≤
        ∫ p, W lower n (V n p) * W other n (V n p) ∂brownianPathLaw := by
    have h := isPositivelyAssociated_brownianBridge_positions hT (x/σ) (y/σ)
      (bridgeLeftGrid T n) (monotone_bridgeLeftGrid T n) (bridgeLeftGrid_zero T n) (bridgeLeftGrid_lt hT n)
      (W lower n) (W other n) (mW lower n) (mW other n)
      (monotone_indicator_gridAbove hσ lower n) (monotone_indicator_gridAbove hσ other n)
      (hW lower n) (hW other n)
    have mProd : Measurable (fun v ↦ W lower n v * W other n v) := (mW lower n).mul (mW other n)
    rw [integral_map (mV n).aemeasurable (mW lower n).aestronglyMeasurable,
      integral_map (mV n).aemeasurable (mW other n).aestronglyMeasurable,
      integral_map (mV n).aemeasurable mProd.aestronglyMeasurable] at h
    exact h
  have hL (wall) := tendsto_integral_indicator_unit (μ := brownianPathLaw)
    (fun n ↦ (mW wall n).comp (mV n)) (fun n p ↦ hW wall n (V n p))
    (tendsto_indicator_gridAbove hT σ x y wall)
  have hProd := tendsto_integral_indicator_unit (μ := brownianPathLaw)
    (fun n ↦ ((mW lower n).comp (mV n)).mul ((mW other n).comp (mV n)))
    (fun n p ↦ ⟨mul_nonneg (hW lower n (V n p)).1 (hW other n (V n p)).1,
      by simpa using (mul_le_mul (hW lower n (V n p)).2
        (hW other n (V n p)).2 (hW other n (V n p)).1 zero_le_one)⟩)
    (fun p ↦ (tendsto_indicator_gridAbove hT σ x y lower p).mul
      (tendsto_indicator_gridAbove hT σ x y other p))
  have hi := le_of_tendsto_of_tendsto' ((hL lower).mul (hL other)) hProd hGrid
  have hEq (p : C(ℝ≥0,ℝ)) : A.indicator (fun _ ↦ (1:ℝ)) p * B.indicator (fun _ ↦ (1:ℝ)) p =
      (A ∩ B).indicator (fun _ ↦ (1:ℝ)) p := by
    by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> simp [ha, hb]
  change (∫ p, A.indicator (fun _ ↦ (1:ℝ)) p ∂brownianPathLaw) *
    (∫ p, B.indicator (fun _ ↦ (1:ℝ)) p ∂brownianPathLaw) ≤ _ at hi
  change _ ≤ ∫ p, A.indicator (fun _ ↦ (1:ℝ)) p * B.indicator (fun _ ↦ (1:ℝ)) p ∂brownianPathLaw at hi
  simp_rw [hEq] at hi
  have mA := (measurableSet_brownianBridgeCrossesLower σ T x y lower).compl
  have mB := (measurableSet_brownianBridgeCrossesLower σ T x y other).compl
  have hOne : (fun _ : C(ℝ≥0,ℝ) ↦ (1:ℝ)) = 1 := rfl
  rw [hOne, integral_indicator_one mA, integral_indicator_one mB, integral_indicator_one (mA.inter mB)] at hi
  have h := ENNReal.ofReal_le_ofReal hi
  simp only [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  exact h

/-- Conditioning the bridge to stay above a lower wall can only reduce the probability of a dip. -/
theorem cond_brownianBridgeDip_avoidsLower_le {σ : ℝ} (hσ : 0 ≤ σ)
    {T : ℝ≥0} (hT : 0 < T) (x y r : ℝ) (lower : C(ℝ≥0,ℝ)) :
    brownianPathLaw[brownianBridgeDip σ T x y r |
      (brownianBridgeCrossesLower σ T x y lower)ᶜ] ≤
      brownianPathLaw (brownianBridgeDip σ T x y r) := by
  let μ := brownianPathLaw
  let A := (brownianBridgeCrossesLower σ T x y lower)ᶜ
  let D := brownianBridgeDip σ T x y r
  have mA : MeasurableSet A := (measurableSet_brownianBridgeCrossesLower σ T x y lower).compl
  have mD : MeasurableSet D := measurableSet_brownianBridgeDip σ T x y r
  have hAssoc : μ A * μ Dᶜ ≤ μ (A ∩ Dᶜ) :=
    measure_brownianBridgeAvoidsLower_inter_ge hσ hT x y lower (ContinuousMap.const _ r)
  have hSplit : μ (A ∩ D) + μ (A ∩ Dᶜ) = μ A := by
    simpa only [Set.sdiff_eq] using measure_inter_add_sdiff (μ := μ) A mD
  have hD : μ D + μ Dᶜ = 1 := by
    simpa only [Set.univ_inter, Set.sdiff_eq, measure_univ] using
      measure_inter_add_sdiff (μ := μ) (univ : Set C(ℝ≥0,ℝ)) mD
  have hI : μ (A ∩ D) ≤ μ A * μ D := by
    apply ENNReal.le_of_add_le_add_right (measure_ne_top μ (A ∩ Dᶜ))
    calc
      μ (A ∩ D) + μ (A ∩ Dᶜ) = μ A := hSplit
      _ = μ A * μ D + μ A * μ Dᶜ := by rw [← mul_add, hD, mul_one]
      _ ≤ μ A * μ D + μ (A ∩ Dᶜ) := add_le_add_right hAssoc _
  change μ[D | A] ≤ μ D
  rw [cond_apply mA]
  by_cases hA : μ A = 0
  · rw [measure_mono_null inter_subset_left hA, mul_zero]
    exact zero_le
  · calc
      (μ A)⁻¹ * μ (A ∩ D) ≤ (μ A)⁻¹ * (μ A * μ D) := mul_le_mul_right hI _
      _ = μ D := by rw [← mul_assoc, ENNReal.inv_mul_cancel hA (measure_ne_top _ _), one_mul]

end HalfSpaceKPZ
