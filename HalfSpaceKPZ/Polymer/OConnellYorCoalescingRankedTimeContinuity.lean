module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingWickTimeContinuity
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedStationarity
import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFullChaos

/-! # Joint stochastic continuity of the canonical ranked Gaussian bridge logs -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The deterministic double-pin Gaussian normalizer is jointly continuous
for positive durations. -/
theorem continuous_oyGaussianConsecutiveNormalizer_time_space (m : ℕ) :
    Continuous (fun p : Ioi (0:ℝ) × ℝ ↦ oyGaussianConsecutiveNormalizer m p.1.val p.2) := by
  let E := Ioi (0:ℝ) × ℝ
  let s (p : E) := p.1.val
  let x (p : E) := p.2
  have hs : Continuous s := continuous_subtypeVal.comp continuous_fst
  have hx : Continuous x := continuous_snd
  have hPos (p : E) : 0 < s p := p.1.property
  have hT : Continuous (fun p : E ↦ √(2*π*s p)) := continuous_sqrt.comp (continuous_const.mul hs)
  have hTI : Continuous (fun p : E ↦ (√(2*π*s p))⁻¹) :=
    hT.inv₀ (fun p ↦ (sqrt_pos.mpr (by positivity [pi_pos,hPos p])).ne')
  have hD : Continuous (fun p : E ↦ -(x p)^2/(2*s p)) :=
    ((hx.pow 2).neg).div₀ (continuous_const.mul hs) (fun p ↦ (mul_pos (by norm_num) (hPos p)).ne')
  have hHeat : Continuous (fun p : E ↦ heatKernel (s p).toNNReal (x p)) := by
    convert hTI.mul (continuous_exp.comp hD) using 1
    funext p
    rw [heatKernel_apply,Real.coe_toNNReal _ (hPos p).le]
    rfl
  have hP : Continuous (fun p : E ↦ ∏ i : Fin m, (s p^i.val)⁻¹) :=
    continuous_finsetProd _ (fun i _ ↦ (hs.pow _).inv₀ (fun p ↦ pow_ne_zero _ (hPos p).ne'))
  exact (hP.mul continuous_const).mul (hHeat.pow m)

private theorem measurable_log_oyGaussianScaledWick (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Measurable (fun ω ↦ log (oyGaussianConsecutiveNormalizer (m+1) t x *
      oyGaussianCoalescingWickLimit m t x ht ω)) :=
  Real.measurable_log.comp (measurable_const.mul (Lp.stronglyMeasurable _).measurable)

private theorem tendstoInMeasure_log_oyGaussianScaledWick_time_space (m : ℕ)
    {t x : ℝ} (ht : 0 < t) {tN xN : ℕ → ℝ} (htN : ∀ N, 0 < tN N)
    (hT : Tendsto tN atTop (𝓝 t)) (hX : Tendsto xN atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw
      (fun N ω ↦ log (oyGaussianConsecutiveNormalizer (m+1) (tN N) (xN N) *
        oyGaussianCoalescingWickLimit m (tN N) (xN N) (htN N) ω)) atTop
      (fun ω ↦ log (oyGaussianConsecutiveNormalizer (m+1) t x *
        oyGaussianCoalescingWickLimit m t x ht ω)) := by
  let S (N : ℕ) : Ioi (0:ℝ) := ⟨tN N, htN N⟩
  let s : Ioi (0:ℝ) := ⟨t,ht⟩
  have hS : Tendsto S atTop (𝓝 s) := tendsto_subtype_rng.mpr hT
  have hA := (continuous_oyGaussianConsecutiveNormalizer_time_space (m+1)).continuousAt.tendsto.comp
    (hS.prodMk_nhds hX)
  obtain ⟨k,hk,hx⟩ := exists_oyGaussianReferencePin ht x
  exact tendstoInMeasure_log_mul_of_tendsto_Lp hA (oyGaussianConsecutiveNormalizer_pos _ ht _)
    (tendsto_oyGaussianCoalescingWickLimit_of_time_space_tendsto m ht htN hT hX)
    (ae_pos_oyGaussianCoalescingWickLimit m ht x hk hx)

/-- Every fixed canonical ranked log is jointly stochastically continuous
in positive duration and its terminal spatial coordinate. -/
theorem tendstoInMeasure_oyGaussianCoalescingRankedLog_of_time_space_tendsto (m : ℕ)
    {t x : ℝ} (ht : 0 < t) {tN xN : ℕ → ℝ} (htN : ∀ N, 0 < tN N)
    (hT : Tendsto tN atTop (𝓝 t)) (hX : Tendsto xN atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw (fun N ↦ oyGaussianCoalescingRankedLog m (tN N) (xN N) (htN N))
      atTop (oyGaussianCoalescingRankedLog m t x ht) := by
  cases m with
  | zero => exact tendstoInMeasure_log_oyGaussianScaledWick_time_space 0 ht htN hT hX
  | succ m =>
    exact tendstoInMeasure_sub_real (μ := whiteNoiseLaw)
      (fun N ↦ (measurable_log_oyGaussianScaledWick (m+1) (htN N) (xN N)).aemeasurable)
      (fun N ↦ (measurable_log_oyGaussianScaledWick m (htN N) (xN N)).aemeasurable)
      (tendstoInMeasure_log_oyGaussianScaledWick_time_space (m+1) ht htN hT hX)
      (tendstoInMeasure_log_oyGaussianScaledWick_time_space m ht htN hT hX)

/-- Stochastic continuity at varying positive-time queries holds jointly
for every finite list of ranks and endpoints on the common noise. -/
theorem tendstoInMeasure_oyGaussianCoalescingRankedLog_finite_time_space {r : ℕ}
    (ranks : Fin r → ℕ) (t x : Fin r → ℝ) (ht : ∀ j, 0 < t j)
    (tN xN : ℕ → Fin r → ℝ) (htN : ∀ N j, 0 < tN N j)
    (hT : ∀ j, Tendsto (fun N ↦ tN N j) atTop (𝓝 (t j)))
    (hX : ∀ j, Tendsto (fun N ↦ xN N j) atTop (𝓝 (x j))) :
    TendstoInMeasure whiteNoiseLaw
      (fun N ω j ↦ oyGaussianCoalescingRankedLog (ranks j) (tN N j) (xN N j) (htN N j) ω)
      atTop (fun ω j ↦ oyGaussianCoalescingRankedLog (ranks j) (t j) (x j) (ht j) ω) :=
  tendstoInMeasure_oyFiniteEndpoints (fun j ↦
    tendstoInMeasure_oyGaussianCoalescingRankedLog_of_time_space_tendsto
      (ranks j) (ht j) (fun N ↦ htN N j) (hT j) (hX j))

end HalfSpaceKPZ.Polymer
