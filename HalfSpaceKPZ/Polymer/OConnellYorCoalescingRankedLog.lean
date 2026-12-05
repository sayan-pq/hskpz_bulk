module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedNormalization

/-! # Exact centering of consecutive ranked OY log partitions -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Consecutive terminal blocks differing by a fixed integral level have
the same limiting drift and centered diffusive position. -/
theorem tendsto_oyCoalescingTerminal_add {t x : ℝ} {k : ℕ → ℕ} (d : ℕ)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦ ((k N+d:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun N : ℕ ↦ (((k N+d:ℕ):ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x) := by
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := hk.add ((tendsto_inv_atTop_zero.comp hN).const_mul (d:ℝ))
  have h₂ := hx.add ((tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hN)).const_mul (d:ℝ))
  exact ⟨by simpa only [Function.comp_def,div_eq_mul_inv,← add_mul,Nat.cast_add,mul_zero,add_zero] using h₁,
    by simpa only [Function.comp_def,div_eq_mul_inv,← add_mul,add_sub_right_comm,Nat.cast_add,mul_zero,add_zero]
      using h₂⟩

private theorem log_oyCoalescingRankedScale {N : ℕ} (hN : 0 < N) (w k : ℕ) (t : ℝ) :
    log (oyCoalescingRankedScale w N k t) =
      log (∏ i : Fin w, √(N:ℝ)*(N:ℝ)^i.val) -
        (w:ℝ)*((N:ℝ)*t) - (oyDiffusiveTemperature N)^2*((w:ℝ)*t)/2 + ((w:ℝ)*(k:ℝ))*log N := by
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hP : 0 < ∏ i : Fin w, √(N:ℝ)*(N:ℝ)^i.val :=
    Finset.prod_pos (fun i _ ↦ mul_pos (sqrt_pos.mpr h) (pow_pos h i.val))
  unfold oyCoalescingRankedScale
  rw [log_mul (mul_pos hP (exp_pos _)).ne' (pow_pos h _).ne',
    log_mul hP.ne' (exp_pos _).ne',log_exp,log_pow,Nat.cast_mul]
  ring

/-- The deterministic centering for one ranked log ratio in the diffusive
normalization. -/
@[expose] def oyCoalescingRankedLogCenter (N k : ℕ) (t : ℝ) : ℝ :=
  ((k:ℝ)+1/2)*log N - (N:ℝ)*t - (oyDiffusiveTemperature N)^2*t/2

theorem log_oyCoalescingRankedScale_sub_succ {N : ℕ} (hN : 0 < N) (m k : ℕ) (t : ℝ) :
    log (oyCoalescingRankedScale (m+1) N k t) - log (oyCoalescingRankedScale m N (k+1) t) =
      oyCoalescingRankedLogCenter N k t := by
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hP : 0 < ∏ i : Fin m, √(N:ℝ)*(N:ℝ)^i.val :=
    Finset.prod_pos (fun i _ ↦ mul_pos (sqrt_pos.mpr h) (pow_pos h i.val))
  rw [log_oyCoalescingRankedScale hN,log_oyCoalescingRankedScale hN,Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_add,Nat.cast_one]
  rw [log_mul hP.ne' (mul_pos (sqrt_pos.mpr h) (pow_pos h _)).ne',
    log_mul (sqrt_pos.mpr h).ne' (pow_pos h _).ne',log_sqrt h.le,log_pow]
  unfold oyCoalescingRankedLogCenter
  ring

/-- Exact identity for one ranked log partition on the common Brownian
lines. The upper bridge ends at `k`, and the lower bridge ends at `k+1`.
Their lines occupy the same shifted ambient box. -/
theorem ae_oyRankedLogPartition_add_coalescingCenter
    {m N k : ℕ} (hN : 0 < N) (hL : k+m ≤ N^2) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      oyRankedLogPartition (k+m) (oyDiffusiveTemperature N)
          (fun j ↦ oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (N^2-(k+m)+j))
          ⟨m,by omega⟩ t + oyCoalescingRankedLogCenter N k t =
        log (oyCoalescingPoissonNormalizer (m+1) N k t * oyCoalescingWickPartition m N k t ω) -
          log (oyCoalescingPoissonNormalizer m N (k+1) t *
            oyRescaledNonintersectingWickPartitionL2 (oyConsecutiveParticleConfiguration m 0)
              (oyConsecutiveParticleConfiguration m (k+1)) N (oyDiffusiveTemperature N) (N^2) 0 t ω) := by
  have hHi := ae_oyRescaledNonintersectingWickPartitionL2_mul_poissonNormalizer_eq_ranked
    (w := m+1) hN hL (show m+1 ≤ k+m+1 by omega) (show k = k+m+1-(m+1) by omega) ht
  have hLo := ae_oyRescaledNonintersectingWickPartitionL2_mul_poissonNormalizer_eq_ranked
    (w := m) hN hL (show m ≤ k+m+1 by omega) (show k+1 = k+m+1-m by omega) ht
  filter_upwards [hHi,hLo] with ω hHi hLo
  unfold oyCoalescingWickPartition oyCoalescingStartPin oyCoalescingEndPin
  rw [hHi,hLo,log_mul (oyCoalescingRankedScale_pos _ hN _ _).ne'
    (oyRankedPartition_pos _ _ _ _ ht).ne',
    log_mul (oyCoalescingRankedScale_pos _ hN _ _).ne' (oyRankedPartition_pos _ _ _ _ ht).ne']
  unfold oyRankedLogPartition
  rw [← log_oyCoalescingRankedScale_sub_succ hN m k t]
  ring

/-- In the empty lower rank, the scaled normalized bridge is one. -/
theorem ae_oyRescaledNonintersectingWickPartitionL2_empty {N : ℕ} (hN : 0 < N) (k L : ℕ)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      oyRescaledNonintersectingWickPartitionL2 (oyConsecutiveParticleConfiguration 0 0)
        (oyConsecutiveParticleConfiguration 0 k) N (oyDiffusiveTemperature N) L 0 t ω = 1 := by
  have hRaw := ae_oyRescaledNonintersectingWickPartitionL2_eq_normalized
    (oyConsecutiveParticleConfiguration 0 0) (oyConsecutiveParticleConfiguration 0 k) hN
    (oyDiffusiveTemperature N) L (fun j ↦ j.elim0) le_rfl ht
  filter_upwards [hRaw] with ω hω
  change oyRescaledNonintersectingWickPartitionL2 (oyConsecutiveParticleConfiguration 0 0)
    (oyConsecutiveParticleConfiguration 0 k) N (oyDiffusiveTemperature N) L 0 t ω = _ at hω
  rw [hω,oyNonintersectingClockVolume,
    ← det_oyPartition_eq_nonintersecting _ _ _ _ _ ht.le (fun j ↦ j.elim0),
    ← det_oyPartition_eq_nonintersecting _ _ _ _ _ ht.le (fun j ↦ j.elim0)]
  simp

end HalfSpaceKPZ.Polymer
