module

public import HalfSpaceKPZ.Polymer.OConnellYorDurationNoiseContinuity
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingTemperaturePerturbation
public import HalfSpaceKPZ.Polymer.OConnellYorWickDurationDilation
import HalfSpaceKPZ.Polymer.WickPullbackContinuity

/-! # Coalescing intermediate disorder at diffusive offsets in duration -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def durationWhiteNoiseLinearIsometry (N : ℕ) {α : ℝ} (hα : 0 < α) :
    Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  Lp.compMeasurePreservingₗᵢ ℝ (oyDurationNoiseReindex N hα) (measurePreserving_oyDurationNoiseReindex N hα)

/-- The time-change noise transforms converge strongly on the exact Gaussian
bridge chaos, by approximating it with bounded finite bridge Wick averages. -/
theorem tendsto_oyDurationWhiteNoiseReindex_gaussian (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ)
    {α : ℕ → ℝ} (hα : ∀ N,0 < α N) (hA : Tendsto α atTop (𝓝 1)) {c : ℝ}
    (hC : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(α N-1)) atTop (𝓝 c)) :
    Tendsto (fun N ↦ Lp.compMeasurePreserving (oyDurationNoiseReindex N (hα N))
        (measurePreserving_oyDurationNoiseReindex N (hα N)) (oyGaussianCoalescingWickLimit m t x ht))
      atTop (𝓝 (oyGaussianCoalescingWickLimit m t (x-c*t) ht)) := by
  let V (N : ℕ) := durationWhiteNoiseLinearIsometry N (hα N)
  let W := oyDurationLimitWhiteNoiseLinearIsometry c
  let Z := oyGaussianCoalescingWickLimit m t x ht
  rw [← oyDurationLimitWhiteNoiseLinearIsometry_gaussian m ht c x]
  change Tendsto (fun N ↦ V N Z) atTop (𝓝 (W Z))
  apply tendsto_isometry_apply_of_approximations _ _ (fun N ↦ (V N).isometry) W.isometry Z
  intro ε hε
  obtain ⟨k,hk,hx⟩ := exists_oyGaussianReferencePin ht x
  have hConv := Metric.tendsto_nhds.mp (tendsto_oyCoalescingWickPartition m ht hk hx) ε hε
  obtain ⟨M,hM,hClose,hBox⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hConv.and (eventually_oyPoissonTerminalBox_le_sq m hk))).exists
  let a := oyConsecutiveParticleConfiguration (m+1) 0
  let b := oyConsecutiveParticleConfiguration (m+1) (k M)
  let μ := oyHistoryClockLaw a b 0 t
  let β := oyDiffusiveTemperature M
  let L := M^2
  let F := oyRescaledHistoryClockTest (a := a) (b := b) M β L 0 t
  have hab (i : Fin (m+1)) : a.level i ≤ b.level i := by dsimp [a,b,oyConsecutiveParticleConfiguration]; omega
  have hL (i : Fin (m+1)) : b.level i ≤ L := by
    dsimp [b,L,oyConsecutiveParticleConfiguration]
    have := i.isLt
    omega
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  have hF : StronglyMeasurable F := (continuous_oyRescaledHistoryClockTest hM β L 0 t).stronglyMeasurable
  have hNorm : ∀ᵐ u ∂μ, ‖F u‖ ≤ √(β^2*((m+1:ℕ):ℝ)*(t-0)) := by
    filter_upwards [ae_oyHistoryClockLaw_mem a b 0 t] with u hu
    exact (norm_oyRescaledHistoryClockTest hM β L hL le_rfl ht u hu).le.trans_eq (by congr 1; ring)
  have hMixture : (∫ u, whiteNoiseWickExpL2 (F u) ∂μ) = oyCoalescingWickPartition m M (k M) t :=
    integral_oyRescaledHistoryClockWick_eq hM β L hL le_rfl ht
  exact ⟨_,(dist_comm _ _).le.trans hClose.le,hMixture ▸
    tendsto_pullback_whiteNoiseWickAverage μ hF hNorm
      (fun N ↦ oyDurationNoiseLinearIsometry N (hα N)) (oyDurationLimitNoiseLinearIsometry c) V W
      (tendsto_oyDurationNoiseLinearIsometry hα hA hC)
      (fun N ↦ compMeasurePreserving_oyDurationWickExp N (hα N))
      (oyDurationLimitWhiteNoiseLinearIsometry_wick c)⟩

/-- The full common-noise intermediate-disorder limit at a varying terminal
duration `α_N*t`. A microscopic duration shear changes the drift endpoint by
`-c*t`, including when the terminal particle index is held fixed. -/
theorem tendsto_oyCoalescingWickPartition_duration (m : ℕ) {t x c : ℝ} {k : ℕ → ℕ}
    (ht : 0 < t) (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    {α : ℕ → ℝ} (hα : ∀ N,0 < α N) (hA : Tendsto α atTop (𝓝 1))
    (hC : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(α N-1)) atTop (𝓝 c)) :
    Tendsto (fun N ↦ oyCoalescingWickPartition m N (k N) (α N*t)) atTop
      (𝓝 (oyGaussianCoalescingWickLimit m t (x-c*t) ht)) := by
  let V (N : ℕ) := durationWhiteNoiseLinearIsometry N (hα N)
  let Y (N : ℕ) := oyRescaledNonintersectingWickPartitionL2
    (oyConsecutiveParticleConfiguration (m+1) 0) (oyConsecutiveParticleConfiguration (m+1) (k N))
    N (oyDiffusiveTemperature N*√(α N)) (N^2) 0 t
  let A := oyGaussianCoalescingWickLimit m t x ht
  let B := oyGaussianCoalescingWickLimit m t (x-c*t) ht
  have hS : Tendsto (fun N ↦ √(α N)) atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hA
    change Tendsto (fun N : ℕ ↦ √(α N)) atTop (𝓝 (√(1:ℝ))) at h
    simpa only [Real.sqrt_one] using h
  have hY : Tendsto Y atTop (𝓝 A) := tendsto_oyCoalescingWickPartition_temperature_mul m ht hk hx hS
    (tendsto_oyCoalescingWickPartition m ht hk hx)
  have hV : Tendsto (fun N ↦ V N A) atTop (𝓝 B) :=
    tendsto_oyDurationWhiteNoiseReindex_gaussian m ht x hα hA hC
  have hBoth : Tendsto (fun N ↦ V N (Y N)) atTop (𝓝 B) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hY (ε/2) (half_pos hε),
      Metric.tendsto_nhds.mp hV (ε/2) (half_pos hε)] with N hY' hV'
    refine (dist_triangle (V N (Y N)) (V N A) B).trans_lt ?_
    rw [(V N).isometry.dist_eq]
    linarith
  refine hBoth.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_oyPoissonTerminalBox_le_sq m hk] with N hN hBox
  let a := oyConsecutiveParticleConfiguration (m+1) 0
  let b := oyConsecutiveParticleConfiguration (m+1) (k N)
  have hab (i : Fin (m+1)) : a.level i ≤ b.level i := by dsimp [a,b,oyConsecutiveParticleConfiguration]; omega
  have hL (i : Fin (m+1)) : b.level i ≤ N^2 := by
    dsimp [b,oyConsecutiveParticleConfiguration]
    have := i.isLt
    omega
  exact (oyRescaledNonintersectingWickPartitionL2_duration_dilation hN (oyDiffusiveTemperature N)
    (N^2) hL hab (hα N) ht).symm

end HalfSpaceKPZ.Polymer
