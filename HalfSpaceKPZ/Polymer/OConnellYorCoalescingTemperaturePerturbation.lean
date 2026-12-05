module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingLimit
public import HalfSpaceKPZ.Polymer.OConnellYorWickDurationDilation
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Small changes in temperature preserve the coalescing Wick limit -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem oyDiffusiveNoisePullback_smul {N : ℕ} (hN : 0 < N) (c : ℝ) (f : NoiseTests) :
    oyDiffusiveNoisePullback N (c • f) = c • oyDiffusiveNoisePullback N f := by
  have hQ : QuasiMeasurePreserving (oyDiffusivePoint N) (volume : Measure (ℝ × ℝ)) volume :=
    ⟨(measurable_oyDiffusivePoint N).aemeasurable,
      (map_volume_oyDiffusivePoint hN).symm ▸ Measure.smul_absolutelyContinuous⟩
  apply Lp.ext
  filter_upwards [coeFn_oyDiffusiveNoisePullback N (c • f),coeFn_oyDiffusiveNoisePullback N f,
    Lp.coeFn_smul c (oyDiffusiveNoisePullback N f),
    hQ.ae_eq_comp (Lp.coeFn_smul c f)] with p h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₄
  rw [h₁,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₂,smul_eq_mul,smul_eq_mul]
  ring

theorem oyRescaledHistoryClockTest_temperature_smul
    {m N : ℕ} {a b : OYParticleConfiguration m} (hN : 0 < N) (β c : ℝ) (L : ℕ)
    (s t : ℝ) (u : OYHistoryClock a b) :
    oyRescaledHistoryClockTest N (β*c) L s t u = c • oyRescaledHistoryClockTest N β L s t u := by
  simp only [oyRescaledHistoryClockTest,oyHistoryNoiseTest, mul_comm β c,mul_smul]
  exact oyDiffusiveNoisePullback_smul hN c _

private theorem integrable_oyRescaledHistoryClockWick
    {m N : ℕ} {a b : OYParticleConfiguration m} (hN : 0 < N) (β : ℝ) (L : ℕ)
    (hL : ∀ i, b.level i ≤ L) (hab : ∀ i, a.level i ≤ b.level i) {t : ℝ} (ht : 0 < t) :
    Integrable (fun u ↦ whiteNoiseWickExpL2 (oyRescaledHistoryClockTest N β L 0 t u))
      (oyHistoryClockLaw a b 0 t) := by
  have := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  apply integrable_whiteNoiseWickExpL2_comp (continuous_oyRescaledHistoryClockTest hN β L 0 t).stronglyMeasurable
  exact (ae_oyHistoryClockLaw_mem a b 0 t).mono
    (fun u hu ↦ (norm_oyRescaledHistoryClockTest hN β L hL le_rfl ht u hu).le)

/-- Multiplying the inverse temperature by c multiplies the exact nth ordered
coefficient by c^n. -/
theorem orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2_temperature_mul
    {m N : ℕ} {a b : OYParticleConfiguration m} (hN : 0 < N) (β c : ℝ) (L n : ℕ)
    (hL : ∀ i, b.level i ≤ L) (hab : ∀ i, a.level i ≤ b.level i) {t : ℝ} (ht : 0 < t) :
    orderedWienerCoefficient n (oyRescaledNonintersectingWickPartitionL2 a b N (β*c) L 0 t) =
      c^n • orderedWienerCoefficient n (oyRescaledNonintersectingWickPartitionL2 a b N β L 0 t) := by
  rw [← integral_oyRescaledHistoryClockWick_eq hN (β*c) L hL le_rfl ht,
    ← integral_oyRescaledHistoryClockWick_eq hN β L hL le_rfl ht,
    orderedWienerCoefficient_integral_whiteNoiseWickExpL2 (integrable_oyRescaledHistoryClockWick hN (β*c) L hL hab ht),
    orderedWienerCoefficient_integral_whiteNoiseWickExpL2 (integrable_oyRescaledHistoryClockWick hN β L hL hab ht)]
  simp_rw [oyRescaledHistoryClockTest_temperature_smul hN β c L 0 t,orderedWickTest_smul,integral_smul]

private theorem tsum_orderedWienerIntegral_oyRescaledNonintersectingWickPartitionL2
    {m N : ℕ} {a b : OYParticleConfiguration m} (hN : 0 < N) (β : ℝ) (L : ℕ)
    (hL : ∀ i, b.level i ≤ L) (hab : ∀ i, a.level i ≤ b.level i) {t : ℝ} (ht : 0 < t) :
    (∑' n, orderedWienerIntegral n
      (orderedWienerCoefficient n (oyRescaledNonintersectingWickPartitionL2 a b N β L 0 t))) =
        oyRescaledNonintersectingWickPartitionL2 a b N β L 0 t := by
  let μ := oyHistoryClockLaw a b 0 t
  let F := oyRescaledHistoryClockTest (a := a) (b := b) N β L 0 t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  have hF : StronglyMeasurable F := (continuous_oyRescaledHistoryClockTest hN β L 0 t).stronglyMeasurable
  have hB : ∀ᵐ u ∂μ, ‖F u‖ ≤ √(β^2*((m:ℝ)*(t-0))) :=
    (ae_oyHistoryClockLaw_mem a b 0 t).mono
      (fun u hu ↦ (norm_oyRescaledHistoryClockTest hN β L hL le_rfl ht u hu).le)
  have hI := integrable_oyRescaledHistoryClockWick hN β L hL hab ht
  have hZ := integral_oyRescaledHistoryClockWick_eq (a := a) hN β L hL le_rfl ht
  calc
    _ = ∑' n, orderedWienerIntegral n (∫ u, orderedWickTest (F u) n ∂μ) := by
      apply tsum_congr
      intro n
      apply congrArg (orderedWienerIntegral n)
      rw [← hZ,orderedWienerCoefficient_integral_whiteNoiseWickExpL2 hI]
    _ = _ := (tsum_orderedWienerIntegral_integral_orderedWickTest hF hB).trans hZ

/-- A temperature factor converging to one leaves the strong fixed-duration
coalescing Wick limit unchanged. The geometric bound at the unperturbed
temperature serves as a summable bound for every fixed chaos order. -/
theorem tendsto_oyCoalescingWickPartition_temperature_mul
    (m : ℕ) {t x : ℝ} {k : ℕ → ℕ} {c : ℕ → ℝ} {Y : Lp ℝ 2 whiteNoiseLaw}
    (ht : 0 < t) (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hc : Tendsto c atTop (𝓝 1))
    (hY : Tendsto (fun N ↦ oyCoalescingWickPartition m N (k N) t) atTop (𝓝 Y)) :
    Tendsto (fun N ↦ oyRescaledNonintersectingWickPartitionL2
      (oyConsecutiveParticleConfiguration (m+1) 0) (oyConsecutiveParticleConfiguration (m+1) (k N))
      N (oyDiffusiveTemperature N*c N) (N^2) 0 t) atTop (𝓝 Y) := by
  let Z (N : ℕ) := oyCoalescingWickPartition m N (k N) t
  let Z' (N : ℕ) := oyRescaledNonintersectingWickPartitionL2
    (oyConsecutiveParticleConfiguration (m+1) 0) (oyConsecutiveParticleConfiguration (m+1) (k N))
    N (oyDiffusiveTemperature N*c N) (N^2) 0 t
  let F (N n : ℕ) := orderedWienerIntegral n (orderedWienerCoefficient n (Z N))
  let G (n : ℕ) := orderedWienerIntegral n (orderedWienerCoefficient n Y)
  have hBox := eventually_oyPoissonTerminalBox_le_sq m hk
  have hN := eventually_gt_atTop (0:ℕ)
  have hGood := hN.and hBox
  have hab (N : ℕ) (i : Fin (m+1)) :
      (oyConsecutiveParticleConfiguration (m+1) 0).level i ≤
        (oyConsecutiveParticleConfiguration (m+1) (k N)).level i := by
    simp [oyConsecutiveParticleConfiguration]
  have hb {N : ℕ} (hn : k N+m ≤ N^2) (i : Fin (m+1)) :
      (oyConsecutiveParticleConfiguration (m+1) (k N)).level i ≤ N^2 := by
    change k N+i.val ≤ N^2
    have := i.isLt
    omega
  have hBase : ∀ᶠ N : ℕ in atTop, (∑' n, F N n) = Z N := hGood.mono fun N h ↦
    tsum_orderedWienerIntegral_oyRescaledNonintersectingWickPartitionL2 h.1 _ _ (hb h.2) (hab N) ht
  have hTemp : ∀ᶠ N : ℕ in atTop, (∑' n, c N^n • F N n) = Z' N := by
    filter_upwards [hGood] with N h
    calc
      _ = ∑' n, orderedWienerIntegral n (orderedWienerCoefficient n (Z' N)) := by
        apply tsum_congr
        intro n
        simp only [F,Z',Z,oyCoalescingWickPartition,oyCoalescingStartPin,oyCoalescingEndPin,
          orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2_temperature_mul h.1 _ _ _ _ (hb h.2) (hab N) ht,
          map_smul]
      _ = _ := tsum_orderedWienerIntegral_oyRescaledNonintersectingWickPartitionL2
        h.1 _ _ (hb h.2) (hab N) ht
  obtain ⟨K,hK⟩ := exists_eventually_oyRescaledNonintersectingWick_coeff_norm_le
    (m := m+1) (Nat.succ_pos m) ht hk hx (L := fun N ↦ N^2) (by simpa only [Nat.add_sub_cancel] using hBox)
  have hNorm : ∀ᶠ N in atTop, ∀ n, ‖F N n‖ ≤ K*(1/2:ℝ)^n := by
    filter_upwards [hK] with N hK n
    simp only [F,LinearIsometry.norm_map]
    exact hK n
  have hCoeff (n : ℕ) : Tendsto (fun N ↦ F N n) atTop (𝓝 (G n)) :=
    (orderedWienerIntegral n).continuous.continuousAt.tendsto.comp
      ((orderedWienerCoefficient n).continuous.continuousAt.tendsto.comp hY)
  have hSummed := (tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left K) hCoeff hNorm).congr' hBase
  have hYeq : (∑' n,G n) = Y := tendsto_nhds_unique hSummed hY
  rw [← hYeq]
  refine (tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(3/4:ℝ)‖ < 1)).mul_left K)
    (fun n ↦ ?_) ?_).congr' hTemp
  · simpa only [one_pow,one_smul] using (hc.pow n).smul (hCoeff n)
  · filter_upwards [hNorm,hc.eventually_const_lt (by norm_num : (0:ℝ)<1),
      hc.eventually_lt_const (by norm_num : (1:ℝ)<3/2)] with N hN hc₁ hc₂ n
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hc₁.le _)]
    have hp := pow_le_pow_left₀ hc₁.le hc₂.le n
    calc
      _ ≤ c N^n*(K*(1/2:ℝ)^n) := mul_le_mul_of_nonneg_left (hN n) (pow_nonneg hc₁.le _)
      _ ≤ (3/2:ℝ)^n*(K*(1/2:ℝ)^n) := mul_le_mul_of_nonneg_right hp ((norm_nonneg _).trans (hN n))
      _ = _ := by rw [mul_left_comm,← mul_pow]; norm_num

end HalfSpaceKPZ.Polymer
