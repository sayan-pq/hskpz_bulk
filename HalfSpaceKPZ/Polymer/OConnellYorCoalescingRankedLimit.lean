module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingLogLimit
import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFullChaos

/-! # Joint coalescing limits for ranks in one ambient Brownian system -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A continuum ranked log partition, including the empty lower partition
at the top rank. -/
@[expose] def oyGaussianCoalescingRankedLog (m : ℕ) (t x : ℝ) (ht : 0 < t)
    (ω : NoiseTests → ℝ) : ℝ :=
  match m with
  | 0 => log (oyGaussianConsecutiveNormalizer 1 t x * oyGaussianCoalescingWickLimit 0 t x ht ω)
  | j+1 => log (oyGaussianConsecutiveNormalizer (j+2) t x * oyGaussianCoalescingWickLimit (j+1) t x ht ω) -
      log (oyGaussianConsecutiveNormalizer (j+1) t x * oyGaussianCoalescingWickLimit j t x ht ω)

/-- The centered rank in a common ambient system with exactly `n+1` lines. -/
@[expose] def oyCenteredCoalescingRankedLog (m n N : ℕ) (t : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  if hm : m ≤ n then
    oyRankedLogPartition n (oyDiffusiveTemperature N)
      (fun j ↦ oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (N^2-n+j))
      ⟨m, Nat.lt_succ_of_le hm⟩ t + oyCoalescingRankedLogCenter N (n-m) t
  else 0

theorem eventually_rank_le_ambient {n : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/N) atTop (𝓝 t)) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, m ≤ n N := by
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually_const_lt (half_lt_self ht),hN.eventually_ge_atTop ((m:ℝ)/(t/2)),
    eventually_gt_atTop (0:ℕ)] with N h₁ h₂ h₃
  have h₁' := (lt_div_iff₀ (Nat.cast_pos.mpr h₃ : 0 < (N:ℝ))).mp h₁
  have h₂' := (div_le_iff₀ (half_pos ht)).mp h₂
  exact_mod_cast (h₂'.trans (by simpa only [mul_comm] using h₁'.le) : (m:ℝ) ≤ n N)

theorem tendsto_oyCoalescingTerminal_sub {t x : ℝ} {n : ℕ → ℕ} (ht : 0 < t)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) (m : ℕ) :
    Tendsto (fun N : ℕ ↦ ((n N-m:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun N : ℕ ↦ (((n N-m:ℕ):ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x) := by
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := hn.sub ((tendsto_inv_atTop_zero.comp hN).const_mul (m:ℝ))
  have h₂ := hx.sub ((tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hN)).const_mul (m:ℝ))
  have hm := eventually_rank_le_ambient ht hn m
  constructor
  · refine (show Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(m:ℝ))/N) atTop (𝓝 t) from ?_).congr' ?_
    · simpa only [Function.comp_apply,div_eq_mul_inv,← sub_mul,mul_zero,sub_zero] using h₁
    · filter_upwards [hm] with N hN
      rw [Nat.cast_sub hN]
  · refine (show Tendsto (fun N : ℕ ↦ (((n N:ℝ)-(m:ℝ))-(N:ℝ)*t)/√(N:ℝ))
      atTop (𝓝 x) from ?_).congr' ?_
    · simp only [mul_zero,sub_zero] at h₂
      convert h₂ using 1
      funext N
      simp only [Function.comp_apply]
      ring
    · filter_upwards [hm] with N hN
      rw [Nat.cast_sub hN]

end HalfSpaceKPZ.Polymer
