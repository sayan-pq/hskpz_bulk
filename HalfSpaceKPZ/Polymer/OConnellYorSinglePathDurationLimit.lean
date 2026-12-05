module

public import HalfSpaceKPZ.Polymer.OConnellYorSinglePathDurationDilation
public import HalfSpaceKPZ.Polymer.OConnellYorSinglePathTemperatureLimit
public import HalfSpaceKPZ.Polymer.OConnellYorDurationNoiseContinuity
public import HalfSpaceKPZ.Probability.SHESpatialSymmetry

/-! # Common-noise limit for an ordinary polymer at a moving duration -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The microscopic duration change becomes a constant spatial shear of
the exact normalized SHE kernel, so the endpoint changes accordingly. -/
theorem oyDurationLimitWhiteNoiseLinearIsometry_normalizedSHE {t : ℝ} (ht : 0 < t) (c x y : ℝ) :
    oyDurationLimitWhiteNoiseLinearIsometry c (oyNormalizedSHEKernel t x y ht) =
      oyNormalizedSHEKernel t x (y+c*t) ht := by
  let w := y+c*t
  let he := measurePreserving_oyCoalescingSpaceShear (-c)
  let W := oyDurationLimitWhiteNoiseLinearIsometry c
  let A := exp (-(-c)*(w-x)-(-c)^2*t/2)
  have hP : W (fullSHEKernel 0 x t y ht) = A • fullSHEKernel 0 x t w ht := by
    change Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
      (fullSHEKernel 0 x t y ht) = _
    rw [fullSHEKernel,fullSHEKernel]
    refine sheChaosKernel_reindex_of_chain_eq (a := (x,0)) (b := (w,t)) (a' := (x,0)) (b' := (y,t))
      (c := A) he (δ := 0) (fun _ ↦ (add_zero _).symm)
      (fullSHEKernelBound (t-0)) ht (fullSHEKernelBound (t-0)) ht ?_
    intro n z
    have hE : spatialAffineOnTime 1 (-c) 0 = oyCoalescingSpaceShear (-c) := by
      funext p
      simp [spatialAffineOnTime,oyCoalescingSpaceShear]
    have hS : oyCoalescingSpaceShear (-c) (x,0) = (x,0) := by simp [oyCoalescingSpaceShear]
    have hT : oyCoalescingSpaceShear (-c) (w,t) = (y,t) := by simp [oyCoalescingSpaceShear,w]
    have h := kernelChain_full_spatialAffineOnTime (by norm_num : (1:ℝ)^2 = 1) (-c) 0 n (x,0) (w,t) ht z
    simpa only [hE,hS,hT,sub_zero,neg_one_mul] using h
  have hHeat : heatKernel t.toNNReal (y-x) = A * heatKernel t.toNNReal (w-x) := by
    have h := heatKernel_add_drift (Real.toNNReal_pos.mpr ht).ne' (w-x) (-c)
    rw [Real.coe_toNNReal _ ht.le] at h
    rw [show w-x+(-c)*t = y-x by unfold w; ring] at h
    exact h
  change W ((heatKernel t.toNNReal (y-x))⁻¹ • fullSHEKernel 0 x t y ht) =
    (heatKernel t.toNNReal (w-x))⁻¹ • fullSHEKernel 0 x t w ht
  rw [map_smul,hP,smul_smul,hHeat,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (exp_ne_zero _),mul_one]

private def oySinglePathDurationWhiteNoiseIsometry (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  Lp.compMeasurePreservingₗᵢ ℝ (oyDurationNoiseReindex N ha) (measurePreserving_oyDurationNoiseReindex N ha)

/-- Ordinary normalized fixed-pin Wick partition convergence when the
reference duration is changed by a diffusive-sized amount. -/
theorem tendsto_oyRescaledWickPartitionL2_duration {t : ℝ} (ht : 0 < t) (x y : ℝ)
    {a : ℕ → ℝ} (ha : ∀ N, 0 < a N) (hA : Tendsto a atTop (𝓝 1)) {c : ℝ}
    (hC : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(a N-1)) atTop (𝓝 c)) :
    Tendsto (fun N ↦ oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N)
      (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 (a N*t)) atTop
      (𝓝 (oyNormalizedSHEKernel t x (y+c*t) ht)) := by
  let V (N : ℕ) := oySinglePathDurationWhiteNoiseIsometry N (ha N)
  let W := oyDurationLimitWhiteNoiseLinearIsometry c
  let Y (N : ℕ) := oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N*√(a N))
    (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 t
  let A := oyNormalizedSHEKernel t x y ht
  have hS : Tendsto (fun N ↦ √(a N)) atTop (𝓝 1) := by simpa only [sqrt_one] using hA.sqrt
  have hY : Tendsto Y atTop (𝓝 A) := tendsto_oyRescaledWickPartitionL2_temperature_mul ht x y hS
  have hV : Tendsto (fun N ↦ V N A) atTop (𝓝 (W A)) :=
    tendsto_pullback_oyNormalizedSHEKernel ht x y (fun N ↦ oyDurationNoiseLinearIsometry N (ha N))
      (oyDurationLimitNoiseLinearIsometry c) V W (tendsto_oyDurationNoiseLinearIsometry ha hA hC)
      (fun N ↦ compMeasurePreserving_oyDurationWickExp N (ha N)) (oyDurationLimitWhiteNoiseLinearIsometry_wick c)
  have hBoth : Tendsto (fun N ↦ V N (Y N)) atTop (𝓝 (W A)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hY (ε/2) (half_pos hε),
      Metric.tendsto_nhds.mp hV (ε/2) (half_pos hε)] with N hY' hV'
    refine (dist_triangle (V N (Y N)) (V N A) (W A)).trans_lt ?_
    rw [(V N).isometry.dist_eq]
    linarith
  rw [show W A = oyNormalizedSHEKernel t x (y+c*t) ht from
    oyDurationLimitWhiteNoiseLinearIsometry_normalizedSHE ht c x y] at hBoth
  refine hBoth.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact (oyRescaledWickPartitionL2_duration_dilation hN _ _ _ (ha N) ht).symm

end HalfSpaceKPZ.Polymer
