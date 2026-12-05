module

public import HalfSpaceKPZ.Polymer.OConnellYorMovingDurationNormalizer
public import HalfSpaceKPZ.Polymer.OConnellYorConsecutiveCompactPin
import Mathlib.Analysis.Calculus.MeanValue

/-! # A compact increment bound for the moving-duration Poisson normalizer -/

noncomputable section

public section

open Filter Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The logarithmic change at fixed lattice pin separates the Poisson
waiting contribution and the jump-count contribution exactly. -/
theorem log_oyCoalescingPoissonNormalizer_duration_eq (w : ℕ) {N : ℕ} (hN : 0 < N)
    (k : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    log (oyCoalescingPoissonNormalizer w N k s) =
      log (oyCoalescingPoissonNormalizer w N k t) -
        (w:ℝ)*(N:ℝ)*(s-t) + (w:ℝ)*(k:ℝ)*log (s/t) := by
  have hα : 0 < s/t := div_pos hs ht
  have hTime : (s/t)*t = s := div_mul_cancel₀ _ ht.ne'
  have h := oyCoalescingPoissonNormalizer_duration_mul w N k t ht.le hα
  rw [hTime] at h
  rw [h,log_mul (mul_pos (exp_pos _) (pow_pos hα _)).ne'
    (oyCoalescingPoissonNormalizer_pos w hN k ht).ne',
    log_mul (exp_pos _).ne' (pow_pos hα _).ne',log_exp,log_pow,Nat.cast_mul]
  field_simp [ht.ne']
  ring

/-- With duration displacement measured in diffusive units, the derivative
is bounded through the centered pin, uniformly as the lattice refines. -/
theorem hasDerivAt_log_oyCoalescingPoissonNormalizer_moving (w : ℕ) {N : ℕ} (hN : 0 < N)
    (k : ℕ) {t c : ℝ} (ht : 0 < t) (hc : 0 < t+c/√(N:ℝ)) :
    HasDerivAt (fun z ↦ log (oyCoalescingPoissonNormalizer w N k (t+z/√(N:ℝ))))
      ((w:ℝ)*(oyConsecutivePinCenter N t k-c)/(t+c/√(N:ℝ))) c := by
  let a : ℝ := √(N:ℝ)
  let S (z : ℝ) := t+z/a
  have ha : 0 < a := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have haSq : a^2 = (N:ℝ) := sq_sqrt (Nat.cast_nonneg N)
  have hS : HasDerivAt S a⁻¹ c := by
    simpa only [S,div_eq_mul_inv,one_mul] using ((hasDerivAt_id' c).mul_const a⁻¹).const_add t
  have hPos : 0 < S c := hc
  let F (z : ℝ) := log (oyCoalescingPoissonNormalizer w N k t)
    -(w:ℝ)*(N:ℝ)*(S z-t) + (w:ℝ)*(k:ℝ)*log (S z/t)
  have hF := ((((hS.sub_const t).const_mul ((w:ℝ)*(N:ℝ))).const_sub
    (log (oyCoalescingPoissonNormalizer w N k t))).add
      (((Real.hasDerivAt_log (div_pos hPos ht).ne').comp c (hS.div_const t)).const_mul ((w:ℝ)*(k:ℝ))))
  have hD : -(w:ℝ)*(N:ℝ)*a⁻¹ + (w:ℝ)*(k:ℝ)*((S c/t)⁻¹*(a⁻¹/t)) =
      (w:ℝ)*(oyConsecutivePinCenter N t k-c)/(t+c/√(N:ℝ)) := by
    change _ = (w:ℝ)*(oyConsecutivePinCenter N t k-c)/S c
    rw [oyConsecutivePinCenter,show √(N:ℝ) = a from rfl]
    rw [← haSq]
    field_simp [ha.ne',ht.ne',hPos.ne']
    dsimp [S]
    field_simp [ha.ne']
    ring
  have hF' : HasDerivAt F (-(w:ℝ)*(N:ℝ)*a⁻¹ + (w:ℝ)*(k:ℝ)*((S c/t)⁻¹*(a⁻¹/t))) c := by
    convert hF using 1
    · rfl
    · ring
  rw [hD] at hF'
  refine hF'.congr_of_eventuallyEq ?_
  have hSC : Continuous S := by unfold S; fun_prop
  filter_upwards [hSC.continuousAt.eventually_const_lt hPos] with z hz
  exact log_oyCoalescingPoissonNormalizer_duration_eq w hN k ht hz

/-- The log Poisson normalizer is uniformly Lipschitz in the diffusive
duration offset, over compact ranges of offsets and centered pins. -/
theorem eventually_log_oyCoalescingPoissonNormalizer_moving_sub_le (w : ℕ)
    {t R B : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, |oyConsecutivePinCenter N t k| ≤ R →
      ∀ c d : ℝ, |c| ≤ B → |d| ≤ B →
      |log (oyCoalescingPoissonNormalizer w N k (t+c/√(N:ℝ))) -
        log (oyCoalescingPoissonNormalizer w N k (t+d/√(N:ℝ)))| ≤
        (2*(w:ℝ)*(R+B)/t)*|c-d| := by
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRoot := Real.tendsto_sqrt_atTop.comp hN
  filter_upwards [eventually_gt_atTop (0:ℕ),hRoot.eventually_ge_atTop (2*B/t)] with N hN hRₙ
  have hS : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hBnd : B/√(N:ℝ) ≤ t/2 := by
    change 2*B/t ≤ √(N:ℝ) at hRₙ
    have h := (div_le_iff₀ ht).mp hRₙ
    apply (div_le_iff₀ hS).mpr
    linarith
  have hPos (z : ℝ) (hz : z ∈ Icc (-B) B) : t/2 ≤ t+z/√(N:ℝ) := by
    have h := div_le_div_of_nonneg_right hz.1 hS.le
    rw [neg_div] at h
    linarith
  intro k hk c d hc hd
  let f (z : ℝ) := log (oyCoalescingPoissonNormalizer w N k (t+z/√(N:ℝ)))
  let f' (z : ℝ) := (w:ℝ)*(oyConsecutivePinCenter N t k-z)/(t+z/√(N:ℝ))
  have hDeriv (z : ℝ) (hz : z ∈ Icc (-B) B) : HasDerivWithinAt f (f' z) (Icc (-B) B) z :=
    (hasDerivAt_log_oyCoalescingPoissonNormalizer_moving w hN k ht ((half_pos ht).trans_le (hPos z hz))).hasDerivWithinAt
  have hBound (z : ℝ) (hz : z ∈ Icc (-B) B) : ‖f' z‖ ≤ 2*(w:ℝ)*(R+B)/t := by
    have hp := (half_pos ht).trans_le (hPos z hz)
    have hAbs := (abs_sub _ _).trans (add_le_add hk (abs_le.mpr hz))
    unfold f'
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,abs_mul,abs_of_nonneg (Nat.cast_nonneg w : 0 ≤ (w:ℝ))]
    have h := mul_le_mul_of_nonneg_left hAbs (Nat.cast_nonneg (α := ℝ) w)
    refine (div_le_div_of_nonneg_right h hp.le).trans ?_
    calc
      _ ≤ ((w:ℝ)*(R+B))/(t/2) := div_le_div_of_nonneg_left (by positivity) (half_pos ht) (hPos z hz)
      _ = _ := by ring
  have h := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hBound
    (abs_le.mp hd) (abs_le.mp hc)
  simpa only [f,Real.norm_eq_abs] using h

end HalfSpaceKPZ.Polymer
