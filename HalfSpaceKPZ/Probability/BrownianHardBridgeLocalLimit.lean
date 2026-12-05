module

public import HalfSpaceKPZ.Probability.BrownianBridgeLocalLimit
public import HalfSpaceKPZ.Probability.BrownianHardScalarKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Microscopic Brownian increments from a compatible one-wall redraw -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- Observe the locally recentered increments of a compact bridge. Times
are clipped to define the observable on every window length. -/
@[expose] def brownianCompactBridgeLocalIncrements {I : Type*} (s : I → ℝ) (r : ℝ≥0)
    (g : Fin 1 → C(Iic (2*r : ℝ≥0),ℝ)) (i : I) : ℝ :=
  (r:ℝ)⁻¹*(g 0 ⟨min (brownianBridgeLocalTime r (s i)) (2*r), min_le_right _ _⟩-
    g 0 ⟨min r (2*r), min_le_right _ _⟩)

theorem continuous_brownianCompactBridgeLocalIncrements {I : Type*} (s : I → ℝ) (r : ℝ≥0) :
    Continuous (brownianCompactBridgeLocalIncrements s r) := by
  exact continuous_pi fun _ ↦ ((continuous_eval_const _).comp (continuous_apply 0) |>.sub
    ((continuous_eval_const _).comp (continuous_apply 0))).const_mul _

private theorem tendsto_integral_cond_of_tendsto_measure_compl_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (mA : ∀ n, MeasurableSet (A n)) (hA : Tendsto (fun n ↦ μ (A n)ᶜ) atTop (𝓝 0))
    (f : ℕ → Ω → ℝ) (mf : ∀ n, Measurable (f n)) {C L : ℝ} (hC : ∀ n ω, ‖f n ω‖ ≤ C)
    (hL : Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 L)) :
    Tendsto (fun n ↦ ∫ ω, f n ω ∂μ[|A n]) atTop (𝓝 L) := by
  have hAc : Tendsto (fun n ↦ (μ (A n)ᶜ).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hA
  have hB : Tendsto (fun n ↦ ∫ ω in (A n)ᶜ, f n ω ∂μ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hAc.const_mul C) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    exact Eventually.of_forall fun n ↦ norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun ω _ ↦ hC n ω)
  have hD : Tendsto (fun n ↦ ∫ ω in A n, f n ω ∂μ) atTop (𝓝 L) := by
    refine (by simpa only [sub_zero] using hL.sub hB : Tendsto _ atTop (𝓝 L)).congr' ?_
    refine Eventually.of_forall fun n ↦ ?_
    have iF : Integrable (f n) μ := Integrable.of_bound (mf n).aestronglyMeasurable C (ae_of_all _ (hC n))
    have he := integral_add_compl (mA n) iF
    linarith only [he]
  have hW : Tendsto (fun n ↦ (μ (A n)).toReal) atTop (𝓝 1) := by
    have he (n : ℕ) : (μ (A n)).toReal = 1-(μ (A n)ᶜ).toReal := by
      have he := measureReal_compl (μ := μ) (mA n)
      rw [probReal_univ] at he
      change (μ (A n)ᶜ).toReal = 1-(μ (A n)).toReal at he
      linarith only [he]
    simpa only [he, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hAc
  have hInv := hW.inv₀ (show (1:ℝ) ≠ 0 by norm_num)
  simp only [inv_one] at hInv
  refine (by simpa only [one_mul] using hInv.mul hD : Tendsto _ atTop (𝓝 L)).congr' ?_
  exact Eventually.of_forall fun n ↦ by
    change ((μ (A n)).toReal)⁻¹ * (∫ ω in A n, f n ω ∂μ) =
      ∫ ω, f n ω ∂((μ (A n))⁻¹ • μ.restrict (A n))
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

/-- The one-wall redraw has the free microscopic Brownian limit when its
pins converge and the wall remains strictly below their common limit. -/
theorem tendsto_integral_brownianHardBridgeLocalIncrements {I : Type*} [Fintype I]
    {σ : ℝ} (hσ : 0 < σ) (s : I → ℝ) {r : ℕ → ℝ≥0} (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0))
    (P : ∀ n : ℕ, BrownianBridgeEndpointPair 1 × C(Iic (2*r n : ℝ≥0),ℝ))
    {z c : ℝ} (hc : c < z) (hx : Tendsto (fun n ↦ (P n).1.1 0) atTop (𝓝 z))
    (hy : Tendsto (fun n ↦ (P n).1.2 0) atTop (𝓝 z))
    (hWall : ∀ᶠ n in atTop, ∀ u, (P n).2 u ≤ c) (f : (I → ℝ) →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ g, f (brownianCompactBridgeLocalIncrements s (r n) g)
      ∂brownianHardNearestLowerCompactKernel 0 σ (mul_pos (by norm_num) (hr n)) (P n)) atTop
      (𝓝 (∫ p, f (fun i ↦ σ*twoSidedBrownianPath p (s i)) ∂brownianPathPairLaw)) := by
  let x (n : ℕ) := (P n).1.1 0
  let y (n : ℕ) := (P n).1.2 0
  let T (n : ℕ) : ℝ≥0 := 2*r n
  have hT n : 0 < T n := mul_pos (by norm_num) (hr n)
  let L (n : ℕ) := brownianBridgeWindowExtend (T n) (fun _ : Fin 1 ↦ (P n).2) 0
  let A (n : ℕ) := (brownianBridgeCrossesLower σ (T n) (x n) (y n) (L n))ᶜ
  let Z (n : ℕ) (p : C(ℝ≥0,ℝ)) (i : I) :=
    (r n:ℝ)⁻¹*(scaledBrownianBridgePath σ (T n) (x n) (y n) p (brownianBridgeLocalTime (r n) (s i))-
      scaledBrownianBridgePath σ (T n) (x n) (y n) p (r n))
  let V (p : BrownianPathPair) (i : I) := σ*twoSidedBrownianPath p (s i)
  have mA (n : ℕ) : MeasurableSet (A n) := (measurableSet_brownianBridgeCrossesLower ..).compl
  have hT₀ : Tendsto T atTop (𝓝 0) := by simpa only [T, mul_zero] using hr₀.const_mul 2
  have hDip := tendsto_measure_brownianBridgeDip_zero hT hT₀ hσ hx hy hc
  have hA : Tendsto (fun n ↦ brownianPathLaw (A n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDip
      (Eventually.of_forall fun n ↦ zero_le)
    filter_upwards [hWall] with n hn
    change brownianPathLaw ((brownianBridgeCrossesLower σ (T n) (x n) (y n) (L n))ᶜ)ᶜ ≤ _
    rw [compl_compl]
    apply measure_mono
    rintro p ⟨u, hu, h⟩
    exact ⟨u, hu, h.trans_le (hn ⟨min u (T n), min_le_right _ _⟩)⟩
  have hDist := tendstoInDistribution_brownianBridgeLocalIncrements hσ s hr hr₀ hx hy
  have hTest := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hDist.forall_aemeasurable hDist.aemeasurable_limit).mp hDist) f
  have mZ n : Measurable (Z n) := by
    have mPath := (measurable_brownianBridgePath (T n) (x n/σ) (y n/σ)).const_smul σ
    exact Measurable.of_eval fun i ↦ (((ContinuousMap.measurable_eval _).comp mPath).sub
      ((ContinuousMap.measurable_eval _).comp mPath)).const_mul _
  have hCond := tendsto_integral_cond_of_tendsto_measure_compl_zero brownianPathLaw A mA hA
    (fun n p ↦ f (Z n p)) (fun n ↦ f.continuous.measurable.comp (mZ n))
    (fun n p ↦ f.norm_coe_le_norm (Z n p)) hTest
  have hTimes : ∀ᶠ n in atTop, ∀ i, brownianBridgeLocalTime (r n) (s i) ≤ T n := by
    rw [eventually_all]
    intro i
    have h : Tendsto (fun n ↦ (r n:ℝ)*s i) atTop (𝓝 0) := by
      have hR : Tendsto (fun n ↦ (r n:ℝ)) atTop (𝓝 0) := NNReal.continuous_coe.continuousAt.tendsto.comp hr₀
      simpa only [zero_mul] using hR.mul_const (s i)
    filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with n hn
    apply Real.toNNReal_le_iff_le_coe.mpr
    have hR : 0 ≤ (r n:ℝ) := (r n).coe_nonneg
    change (r n:ℝ)+(r n:ℝ)^2*s i ≤ 2*(r n:ℝ)
    nlinarith only [mul_le_mul_of_nonneg_left hn.le hR]
  refine hCond.congr' ?_
  filter_upwards [hWall, hx.eventually_const_lt hc, hy.eventually_const_lt hc, hTimes] with n hw hxn hyn ht
  let S (p : C(ℝ≥0,ℝ)) (_ : Fin 1) := (scaledBrownianBridgePath σ (T n) (x n) (y n) p).restrict (Iic (T n))
  have mS : Measurable S := Measurable.of_eval fun _ ↦
    (ContinuousMap.continuous_precomp (⟨Subtype.val, continuous_subtypeVal⟩ : C(Iic (T n),ℝ≥0))).measurable.comp
      ((measurable_brownianBridgePath _ _ _).const_smul σ)
  have hMap : brownianHardNearestLowerCompactKernel 0 σ (hT n) (P n) = (brownianPathLaw[|A n]).map S := by
    ext W mW
    rw [Measure.map_apply mS mW]
    exact brownianHardNearestLowerCompactKernel_scalar_measure hσ (hT n) (P n)
      ((hw _).trans_lt hxn) ((hw _).trans_lt hyn) mW
  have hMid : r n ≤ T n := by
    change r n ≤ 2*r n
    rw [two_mul]
    exact le_add_of_nonneg_right (zero_le : (0:ℝ≥0) ≤ r n)
  have hEval (p : C(ℝ≥0,ℝ)) : brownianCompactBridgeLocalIncrements s (r n) (S p) = Z n p := by
    funext i
    change (r n:ℝ)⁻¹*(scaledBrownianBridgePath σ (T n) (x n) (y n) p (min _ _) -
      scaledBrownianBridgePath σ (T n) (x n) (y n) p (min _ _)) = _
    rw [min_eq_left (ht i), min_eq_left hMid]
  rw [hMap]
  let H : (Fin 1 → C(Iic (T n),ℝ)) → ℝ := f ∘ brownianCompactBridgeLocalIncrements s (r n)
  change _ = ∫ g, H g ∂(brownianPathLaw[|A n]).map S
  rw [integral_map mS.aemeasurable
    (f.continuous.comp (continuous_brownianCompactBridgeLocalIncrements s (r n))).aestronglyMeasurable]
  change _ = ∫ p, f (brownianCompactBridgeLocalIncrements s (r n) (S p)) ∂brownianPathLaw[|A n]
  simp only [hEval]

end HalfSpaceKPZ
