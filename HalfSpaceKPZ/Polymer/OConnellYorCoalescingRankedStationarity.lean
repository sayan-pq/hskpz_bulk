module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedLimit
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingWickShear

/-! # Parabolic spatial stationarity of the canonical coalescing ranked logs -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Add back the deterministic quadratic spatial profile of a ranked log. -/
@[expose] def oyParabolicGaussianCoalescingRankedLog (m : ℕ) (t x : ℝ) (ht : 0 < t)
    (ω : NoiseTests → ℝ) : ℝ :=
  oyGaussianCoalescingRankedLog m t x ht ω+x^2/(2*t)

private theorem ae_log_oyGaussianCoalescingWick_withNormalizer_shear (m : ℕ)
    {t : ℝ} (ht : 0 < t) (v x : ℝ) :
    (fun ω ↦ log (oyGaussianConsecutiveNormalizer (m+1) t (x+v*t) *
      oyGaussianCoalescingWickLimit m t (x+v*t) ht ω)) =ᵐ[whiteNoiseLaw]
    fun ω ↦ -((m+1:ℕ):ℝ)*v*x-((m+1:ℕ):ℝ)*v^2*t/2 +
      log (oyGaussianConsecutiveNormalizer (m+1) t x *
        oyGaussianCoalescingWickLimit m t x ht
          (reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear v) ω)) := by
  let he := measurePreserving_oyCoalescingSpaceShear v
  let R := reindexWhiteNoise he
  have hR : MeasurePreserving R whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise he
  obtain ⟨k,hk,hx⟩ := exists_oyGaussianReferencePin ht x
  have hPos := hR.quasiMeasurePreserving.ae (ae_pos_oyGaussianCoalescingWickLimit m ht x hk hx)
  have hW := Lp.coeFn_compMeasurePreserving (oyGaussianCoalescingWickLimit m t x ht) hR
  rw [oyGaussianCoalescingWickLimit_shear m ht v x] at hW
  filter_upwards [hW,hPos] with ω hω hPositive
  change log (oyGaussianConsecutiveNormalizer (m+1) t (x+v*t)*
      oyGaussianCoalescingWickLimit m t (x+v*t) ht ω) =
    -((m+1:ℕ):ℝ)*v*x-((m+1:ℕ):ℝ)*v^2*t/2 +
      log (oyGaussianConsecutiveNormalizer (m+1) t x*oyGaussianCoalescingWickLimit m t x ht (R ω))
  rw [hω,oyGaussianConsecutiveNormalizer_shear _ ht v x,mul_assoc]
  simp only [Function.comp_apply]
  rw [log_mul (exp_pos _).ne' (mul_pos (oyGaussianConsecutiveNormalizer_pos _ ht _) hPositive).ne',log_exp]

/-- Every parabolically corrected ranked log obeys the same spatial shear
on the common white noise. -/
theorem ae_oyParabolicGaussianCoalescingRankedLog_shear (m : ℕ)
    {t : ℝ} (ht : 0 < t) (v x : ℝ) :
    oyParabolicGaussianCoalescingRankedLog m t (x+v*t) ht =ᵐ[whiteNoiseLaw]
      oyParabolicGaussianCoalescingRankedLog m t x ht ∘
        reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear v) := by
  cases m with
  | zero =>
    filter_upwards [ae_log_oyGaussianCoalescingWick_withNormalizer_shear 0 ht v x] with ω hω
    simp only [oyParabolicGaussianCoalescingRankedLog,oyGaussianCoalescingRankedLog,Function.comp_apply]
    rw [hω]
    push_cast
    field_simp [ht.ne']
    ring
  | succ m =>
    filter_upwards [ae_log_oyGaussianCoalescingWick_withNormalizer_shear (m+1) ht v x,
      ae_log_oyGaussianCoalescingWick_withNormalizer_shear m ht v x] with ω hHi hLo
    simp only [oyParabolicGaussianCoalescingRankedLog,oyGaussianCoalescingRankedLog,Function.comp_apply]
    rw [hHi,hLo]
    push_cast
    field_simp [ht.ne']
    ring

theorem measurable_oyParabolicGaussianCoalescingRankedLog (m : ℕ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Measurable (oyParabolicGaussianCoalescingRankedLog m t x ht) := by
  have hM (r : ℕ) : Measurable (fun ω ↦
      log (oyGaussianConsecutiveNormalizer (r+1) t x*oyGaussianCoalescingWickLimit r t x ht ω)) :=
    Real.measurable_log.comp (measurable_const.mul (Lp.stronglyMeasurable _).measurable)
  cases m with
  | zero => exact (hM 0).add_const _
  | succ m => exact ((hM (m+1)).sub (hM m)).add_const _

/-- Joint stationarity extends to arbitrary finite lists of spatial points
and ranked log partitions, at every common positive duration. -/
theorem map_oyParabolicGaussianCoalescingRankedLog_spatial_shift {r : ℕ} {t : ℝ}
    (ht : 0 < t) (a : ℝ) (ranks : Fin r → ℕ) (x : Fin r → ℝ) :
    whiteNoiseLaw.map (fun ω j ↦ oyParabolicGaussianCoalescingRankedLog (ranks j) t (x j+a) ht ω) =
      whiteNoiseLaw.map (fun ω j ↦ oyParabolicGaussianCoalescingRankedLog (ranks j) t (x j) ht ω) := by
  let v := a/t
  let R := reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear v)
  let W (ω : NoiseTests → ℝ) (j : Fin r) := oyParabolicGaussianCoalescingRankedLog (ranks j) t (x j) ht ω
  have hR : MeasurePreserving R whiteNoiseLaw whiteNoiseLaw :=
    measurePreserving_reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear v)
  have hW : Measurable W := Measurable.of_eval fun j ↦
    measurable_oyParabolicGaussianCoalescingRankedLog (ranks j) ht (x j)
  have hEq (j : Fin r) :
      (fun ω ↦ oyParabolicGaussianCoalescingRankedLog (ranks j) t (x j+a) ht ω) =ᵐ[whiteNoiseLaw]
      fun ω ↦ W (R ω) j := by
    have h := ae_oyParabolicGaussianCoalescingRankedLog_shear (ranks j) ht v (x j)
    rw [show v*t = a by dsimp only [v]; exact div_mul_cancel₀ a ht.ne'] at h
    exact h
  rw [Measure.map_congr ((ae_all_iff.mpr hEq).mono (fun _ h ↦ funext h))]
  change whiteNoiseLaw.map (W ∘ R) = whiteNoiseLaw.map W
  rw [← Measure.map_map hW hR.measurable,hR.map_eq]

private theorem measurable_log_gaussianPartition (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Measurable (fun ω ↦ log (oyGaussianConsecutiveNormalizer (m+1) t x *
      oyGaussianCoalescingWickLimit m t x ht ω)) :=
  Real.measurable_log.comp (measurable_const.mul (Lp.stronglyMeasurable _).measurable)

private theorem tendstoInMeasure_log_gaussianPartition (m : ℕ) {t : ℝ} (ht : 0 < t)
    {x : ℝ} {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw (fun N ω ↦ log (oyGaussianConsecutiveNormalizer (m+1) t (z N) *
      oyGaussianCoalescingWickLimit m t (z N) ht ω)) atTop
      (fun ω ↦ log (oyGaussianConsecutiveNormalizer (m+1) t x *
        oyGaussianCoalescingWickLimit m t x ht ω)) := by
  have hNormalizer : Continuous (oyGaussianConsecutiveNormalizer (m+1) t) := by
    unfold oyGaussianConsecutiveNormalizer
    exact continuous_const.mul ((continuous_heatKernel t.toNNReal).pow (m+1))
  obtain ⟨k,hk,hx⟩ := exists_oyGaussianReferencePin ht x
  have hW := continuous_oyGaussianCoalescingWickLimit m ht
  exact tendstoInMeasure_log_mul_of_tendsto_Lp (hNormalizer.continuousAt.tendsto.comp hz)
    (oyGaussianConsecutiveNormalizer_pos _ ht _) (hW.continuousAt.tendsto.comp hz)
    (ae_pos_oyGaussianCoalescingWickLimit m ht x hk hx)

private theorem measurable_oyGaussianCoalescingRankedLog (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Measurable (oyGaussianCoalescingRankedLog m t x ht) := by
  cases m with
  | zero => exact measurable_log_gaussianPartition 0 ht x
  | succ m => exact (measurable_log_gaussianPartition (m+1) ht x).sub (measurable_log_gaussianPartition m ht x)

/-- The canonical ranked logs are stochastically continuous in the spatial
coordinate on the common noise. -/
theorem tendstoInMeasure_oyGaussianCoalescingRankedLog_of_tendsto (m : ℕ)
    {t : ℝ} (ht : 0 < t) {x : ℝ} {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw (fun N ↦ oyGaussianCoalescingRankedLog m t (z N) ht) atTop
      (oyGaussianCoalescingRankedLog m t x ht) := by
  cases m with
  | zero => exact tendstoInMeasure_log_gaussianPartition 0 ht hz
  | succ m =>
    exact tendstoInMeasure_sub_real (μ := whiteNoiseLaw)
      (fun N ↦ (measurable_log_gaussianPartition (m+1) ht (z N)).aemeasurable)
      (fun N ↦ (measurable_log_gaussianPartition m ht (z N)).aemeasurable)
      (tendstoInMeasure_log_gaussianPartition (m+1) ht hz) (tendstoInMeasure_log_gaussianPartition m ht hz)

/-- The parabolically corrected ranked logs are also stochastically continuous. -/
theorem tendstoInMeasure_oyParabolicGaussianCoalescingRankedLog_of_tendsto (m : ℕ)
    {t : ℝ} (ht : 0 < t) {x : ℝ} {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x)) :
    TendstoInMeasure whiteNoiseLaw (fun N ↦ oyParabolicGaussianCoalescingRankedLog m t (z N) ht) atTop
      (oyParabolicGaussianCoalescingRankedLog m t x ht) := by
  have hDet : TendstoInMeasure whiteNoiseLaw
      (fun N (_ : NoiseTests → ℝ) ↦ -((z N)^2/(2*t))) atTop (fun _ ↦ -(x^2/(2*t))) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ stronglyMeasurable_const.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ ((hz.pow 2).div_const _).neg)
  change TendstoInMeasure whiteNoiseLaw
    (fun N ω ↦ oyGaussianCoalescingRankedLog m t (z N) ht ω+(z N)^2/(2*t)) atTop
    (fun ω ↦ oyGaussianCoalescingRankedLog m t x ht ω+x^2/(2*t))
  simpa only [sub_neg_eq_add] using
    tendstoInMeasure_sub_real
      (fun N ↦ (measurable_oyGaussianCoalescingRankedLog m ht (z N)).aemeasurable)
      (fun _ ↦ aemeasurable_const)
      (tendstoInMeasure_oyGaussianCoalescingRankedLog_of_tendsto m ht hz) hDet

end HalfSpaceKPZ.Polymer
