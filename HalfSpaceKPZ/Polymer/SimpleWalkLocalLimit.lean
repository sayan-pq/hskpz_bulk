module

public import HalfSpaceKPZ.Polymer.SimpleWalkMass
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full-space local limit for the parity-sensitive simple walk -/

public section

open Filter
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The even entropy governing the binomial mass at a rescaled displacement. -/
@[expose] noncomputable def entropy (u : ℝ) : ℝ :=
  ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2

theorem abs_entropy_sub_sq_div_two_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |entropy u - u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have hu1 : |u| < 1 := by linarith
  have hu2 := abs_le.mp hu
  have hplus : |Real.log (1 + u) - u + u ^ 2 / 2| ≤ |u| ^ 3 / (1 - |u|) := by
    convert Real.abs_log_sub_add_sum_range_le (x := -u) (by simpa using hu1) 2 using 1
    · congr 1
      norm_num [Finset.sum_range_succ]
      ring
    · simp
  have hminus : |Real.log (1 - u) + u + u ^ 2 / 2| ≤ |u| ^ 3 / (1 - |u|) := by
    convert Real.abs_log_sub_add_sum_range_le (x := u) hu1 2 using 1
    congr 1
    norm_num [Finset.sum_range_succ]
    ring
  have ha : 0 ≤ (1 + u) / 2 := by linarith
  have hb : 0 ≤ (1 - u) / 2 := by linarith
  have hrearrange :
      entropy u - u ^ 2 / 2 =
        ((1 + u) / 2) * (Real.log (1 + u) - u + u ^ 2 / 2) +
        ((1 - u) / 2) * (Real.log (1 - u) + u + u ^ 2 / 2) := by
    unfold entropy
    ring
  rw [hrearrange]
  calc
    _ ≤ |((1 + u) / 2) * (Real.log (1 + u) - u + u ^ 2 / 2)| +
        |((1 - u) / 2) * (Real.log (1 - u) + u + u ^ 2 / 2)| := abs_add_le ..
    _ ≤ ((1 + u) / 2) * (|u| ^ 3 / (1 - |u|)) +
        ((1 - u) / 2) * (|u| ^ 3 / (1 - |u|)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hplus ha) (mul_le_mul_of_nonneg_left hminus hb)
    _ = |u| ^ 3 / (1 - |u|) := by ring
    _ ≤ 2 * |u| ^ 3 := by
      apply (div_le_iff₀ (sub_pos.mpr hu1)).2
      have hp : 0 ≤ |u| ^ 3 := by positivity
      nlinarith [mul_nonneg hp (show 0 ≤ 1 - 2 * |u| by linarith)]

/-- The quadratic approximation after multiplication by any eventually nonnegative scale. -/
theorem tendsto_mul_entropy {ι : Type*} {l : Filter ι} {a u : ι → ℝ} {v : ℝ}
    (hu : Tendsto u l (𝓝 0)) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hquad : Tendsto (fun i ↦ a i * u i ^ 2) l (𝓝 v)) :
    Tendsto (fun i ↦ a i * entropy (u i)) l (𝓝 (v / 2)) := by
  have huabs : Tendsto (fun i ↦ |u i|) l (𝓝 0) := by simpa using hu.abs
  have hfit : ∀ᶠ i in l, |u i| ≤ 1 / 2 :=
    (huabs.eventually_lt_const (by norm_num)).mono fun _ h ↦ h.le
  have hupper : Tendsto (fun i ↦ 2 * (a i * u i ^ 2) * |u i|) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hquad).mul huabs
  have herror : Tendsto (fun i ↦ a i * (entropy (u i) - u i ^ 2 / 2)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g0 := hupper)
    filter_upwards [ha, hfit] with i hai hui
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hai]
    calc
      _ ≤ a i * (2 * |u i| ^ 3) :=
        mul_le_mul_of_nonneg_left (abs_entropy_sub_sq_div_two_le hui) hai
      _ = 2 * (a i * u i ^ 2) * |u i| := by
        rw [pow_succ, sq_abs]
        ring
  have hsum := herror.add (hquad.div_const 2)
  convert hsum using 1
  · ext i
    ring
  · simp

/-- The small displacement ratio and the quadratic term in the diffusive scaling. -/
theorem tendsto_walk_displacement_ratios {n : ℕ → ℕ} {z : ℕ → ℤ} {t x : ℝ} (ht : 0 < t)
    (hn : Tendsto (fun N : ℕ ↦ (n N : ℝ) / N) atTop (𝓝 t))
    (hz : Tendsto (fun N : ℕ ↦ (z N : ℝ) / Real.sqrt N) atTop (𝓝 x)) :
    Tendsto (fun N ↦ (z N : ℝ) / n N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (n N : ℝ) * ((z N : ℝ) / n N) ^ 2) atTop (𝓝 (x ^ 2 / t)) := by
  have hcast : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsteps : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := hcast.num ht hn
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop := Real.tendsto_sqrt_atTop.comp hcast
  have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hsqrt
  have hfirst : Tendsto
      (fun N : ℕ ↦ ((z N : ℝ) / Real.sqrt N) / ((n N : ℝ) / N) * (Real.sqrt N)⁻¹)
      atTop (𝓝 (x / t * 0)) := (hz.div hn ht.ne').mul hinv
  have hsecond := (hz.pow 2).div hn ht.ne'
  constructor
  · have hlimit : Tendsto
        (fun N : ℕ ↦ ((z N : ℝ) / Real.sqrt N) / ((n N : ℝ) / N) * (Real.sqrt N)⁻¹)
        atTop (𝓝 0) := by simpa only [mul_zero] using hfirst
    apply hlimit.congr'
    filter_upwards [hcast.eventually_gt_atTop 0, hsteps.eventually_gt_atTop 0] with N hN hnN
    have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN
    let s := Real.sqrt (N : ℝ)
    have hs' : s ≠ 0 := hs.ne'
    have hsq : s ^ 2 = (N : ℝ) := Real.sq_sqrt hN.le
    change ((z N : ℝ) / s) / ((n N : ℝ) / N) * s⁻¹ = (z N : ℝ) / n N
    rw [← hsq]
    field_simp [hs', hnN.ne']
  · have hlimit : Tendsto (fun N : ℕ ↦ ((z N : ℝ) / Real.sqrt N) ^ 2 / ((n N : ℝ) / N))
        atTop (𝓝 (x ^ 2 / t)) := hsecond
    apply hlimit.congr'
    filter_upwards [hcast.eventually_gt_atTop 0, hsteps.eventually_gt_atTop 0] with N hN hnN
    have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN
    let s := Real.sqrt (N : ℝ)
    have hs' : s ≠ 0 := hs.ne'
    have hsq : s ^ 2 = (N : ℝ) := Real.sq_sqrt hN.le
    change ((z N : ℝ) / s) ^ 2 / ((n N : ℝ) / N) = (n N : ℝ) * ((z N : ℝ) / n N) ^ 2
    rw [← hsq]
    field_simp [hs', hnN.ne']

section StirlingDecomposition

open Real

/-- Exact decomposition of the binomial mass, for positive counts of both step types. -/
theorem choose_mass_stirling (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ((1 / 2 : ℝ) ^ (k + l)) * ((k + l).choose k : ℝ) =
      Stirling.stirlingSeq (k + l) / (Stirling.stirlingSeq k * Stirling.stirlingSeq l) *
        (sqrt (2 * ((k + l : ℕ) : ℝ)) / (sqrt (2 * (k : ℝ)) * sqrt (2 * (l : ℝ)))) *
        exp (-((k + l : ℕ) : ℝ) * entropy (((k : ℝ) - l) / ((k + l : ℕ) : ℝ))) := by
  let n := k + l
  change ((1 / 2 : ℝ) ^ n) * (n.choose k : ℝ) = _
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlr : 0 < (l : ℝ) := by exact_mod_cast hl
  have hnr : 0 < (n : ℝ) := by unfold n; positivity
  have hn_cast : (n : ℝ) = (k : ℝ) + (l : ℝ) := by simp [n]
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hlf : (l.factorial : ℝ) ≠ 0 := by positivity
  have hf : ((n.choose k : ℕ) : ℝ) = n.factorial / ((k.factorial : ℝ) * l.factorial) := by
    apply (eq_div_iff (mul_ne_zero hkf hlf)).2
    have h := Nat.choose_mul_factorial_mul_factorial (n := n) (k := k) (by simp [n])
    have hsub : n - k = l := by simp [n]
    rw [hsub] at h
    simpa only [← Nat.cast_mul, ← Nat.mul_assoc] using congrArg (fun v : ℕ ↦ (v : ℝ)) h
  have hplus : 1 + ((k : ℝ) - (l : ℝ)) / n = 2 * (k : ℝ) / n := by
    field_simp [hnr.ne']
    rw [hn_cast]
    ring
  have hminus : 1 - ((k : ℝ) - (l : ℝ)) / n = 2 * (l : ℝ) / n := by
    field_simp [hnr.ne']
    rw [hn_cast]
    ring
  have hexp : (1 / 2 : ℝ) ^ n * ((n : ℝ) / exp 1) ^ n /
      (((k : ℝ) / exp 1) ^ k * ((l : ℝ) / exp 1) ^ l) =
      exp (-(n : ℝ) * entropy (((k : ℝ) - l) / n)) := by
    have hpos : 0 < (1 / 2 : ℝ) ^ n * ((n : ℝ) / exp 1) ^ n /
        (((k : ℝ) / exp 1) ^ k * ((l : ℝ) / exp 1) ^ l) := by positivity
    rw [← exp_log hpos]
    congr 1
    rw [entropy, hplus, hminus]
    simp (disch := positivity) only [log_mul, log_div, log_pow, log_exp, log_one]
    field_simp [hnr.ne']
    rw [hn_cast]
    ring
  change (1 / 2 : ℝ) ^ n * (n.choose k : ℝ) =
    Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq l) *
      (sqrt (2 * (n : ℝ)) / (sqrt (2 * (k : ℝ)) * sqrt (2 * (l : ℝ)))) *
      exp (-(n : ℝ) * entropy (((k : ℝ) - l) / n))
  rw [hf, ← hexp, Stirling.stirlingSeq, Stirling.stirlingSeq, Stirling.stirlingSeq]
  have hnroot : sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
  have hkroot : sqrt (2 * (k : ℝ)) ≠ 0 := by positivity
  have hlroot : sqrt (2 * (l : ℝ)) ≠ 0 := by positivity
  have hnpow : ((n : ℝ) / exp 1) ^ n ≠ 0 := by positivity
  have hkpow : ((k : ℝ) / exp 1) ^ k ≠ 0 := by positivity
  have hlpow : ((l : ℝ) / exp 1) ^ l ≠ 0 := by positivity
  field_simp [hkf, hlf, hnroot, hkroot, hlroot, hnpow, hkpow, hlpow]

/-- Normalizing by the parity-correct factor can be expressed using bounded ratios. -/
theorem scaled_sqrt_ratio {N n k l : ℝ} (hN : 0 ≤ N)
    (hn : 0 < n) (hk : 0 < k) (hl : 0 < l) :
    (sqrt N / 2) * (sqrt (2 * n) / (sqrt (2 * k) * sqrt (2 * l))) =
      sqrt (N / n) * sqrt 2 / (2 * sqrt (2 * k / n) * sqrt (2 * l / n)) := by
  rw [sqrt_div hN, sqrt_div (by positivity : 0 ≤ 2 * k), sqrt_div (by positivity : 0 ≤ 2 * l),
    sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hnroot : sqrt n ≠ 0 := by positivity
  have hkroot : sqrt (2 * k) ≠ 0 := by positivity
  have hlroot : sqrt (2 * l) ≠ 0 := by positivity
  field_simp [hnroot, hkroot, hlroot]

end StirlingDecomposition

private def positiveStepCount (n : ℕ) (z : ℤ) : ℕ := (((n : ℤ) + z) / 2).toNat

private def negativeStepCount (n : ℕ) (z : ℤ) : ℕ := n - positiveStepCount n z

private theorem walkCounts_eventually {n : ℕ → ℕ} {z : ℕ → ℤ}
    (hn : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop)
    (hz : Tendsto (fun N ↦ (z N : ℝ) / n N) atTop (𝓝 0))
    (hpar : ∀ᶠ N in atTop, Even ((n N : ℤ) + z N)) :
    ∀ᶠ N in atTop, let k := positiveStepCount (n N) (z N)
      let l := negativeStepCount (n N) (z N)
      0 < k ∧ 0 < l ∧ k + l = n N ∧ (k : ℤ) - l = z N := by
  have hsmall : ∀ᶠ N in atTop, |(z N : ℝ) / n N| < 1 := by
    have ha : Tendsto (fun N ↦ |(z N : ℝ) / n N|) atTop (𝓝 0) := by simpa using hz.abs
    exact ha.eventually_lt_const zero_lt_one
  filter_upwards [hn.eventually_gt_atTop 0, hsmall, hpar] with N hnN hzN hparN
  have hlow := (lt_div_iff₀ hnN).mp (abs_lt.mp hzN).1
  have hhigh := (div_lt_iff₀ hnN).mp (abs_lt.mp hzN).2
  have hlo : -(n N : ℤ) < z N := by exact_mod_cast (by simpa using hlow : -(n N : ℝ) < (z N : ℝ))
  have hhi : z N < (n N : ℤ) := by exact_mod_cast (by simpa using hhigh : (z N : ℝ) < (n N : ℝ))
  obtain ⟨c, hc⟩ := hparN
  simp only [positiveStepCount, negativeStepCount]
  omega

private theorem walkCounts_ratios {n : ℕ → ℕ} {z : ℕ → ℤ}
    (hn : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop)
    (hz : Tendsto (fun N ↦ (z N : ℝ) / n N) atTop (𝓝 0))
    (hpar : ∀ᶠ N in atTop, Even ((n N : ℤ) + z N)) :
    Tendsto (fun N ↦ (positiveStepCount (n N) (z N) : ℝ) / n N) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun N ↦ (negativeStepCount (n N) (z N) : ℝ) / n N) atTop (𝓝 (1 / 2)) := by
  have hcounts := walkCounts_eventually hn hz hpar
  constructor
  · have hlim : Tendsto (fun N ↦ (1 + (z N : ℝ) / n N) / 2) atTop (𝓝 (1 / 2)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hz).div_const (2 : ℝ)
    apply hlim.congr'
    filter_upwards [hn.eventually_gt_atTop 0, hcounts] with N hnN hcount
    obtain ⟨_, _, hsum, hdiff⟩ := hcount
    have hsumR := congrArg (fun m : ℕ ↦ (m : ℝ)) hsum
    have hdiffR := congrArg (fun m : ℤ ↦ (m : ℝ)) hdiff
    push_cast at hsumR hdiffR
    field_simp [hnN.ne']
    linarith
  · have hlim : Tendsto (fun N ↦ (1 - (z N : ℝ) / n N) / 2) atTop (𝓝 (1 / 2)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hz).div_const (2 : ℝ)
    apply hlim.congr'
    filter_upwards [hn.eventually_gt_atTop 0, hcounts] with N hnN hcount
    obtain ⟨_, _, hsum, hdiff⟩ := hcount
    have hsumR := congrArg (fun m : ℕ ↦ (m : ℝ)) hsum
    have hdiffR := congrArg (fun m : ℤ ↦ (m : ℝ)) hdiff
    push_cast at hsumR hdiffR
    field_simp [hnN.ne']
    linarith

private theorem sqrt_double_ratio {a b : ℕ → ℕ}
    (h : Tendsto (fun N ↦ (a N : ℝ) / b N) atTop (𝓝 (1 / 2))) :
    Tendsto (fun N ↦ Real.sqrt (2 * (a N : ℝ) / b N)) atTop (𝓝 1) := by
  have h₂ : Tendsto (fun N ↦ 2 * ((a N : ℝ) / b N)) atTop (𝓝 (2 * (1 / 2))) :=
    tendsto_const_nhds.mul h
  simpa only [mul_div_assoc, (by norm_num : (2 : ℝ) * (1 / 2) = 1), Real.sqrt_one] using h₂.sqrt

/-- The full-space local limit at diffusive scale, including sequences that visit zero.
The factor `√N/2` accounts for the spacing of the admissible parity class. -/
theorem tendsto_simpleWalkMass_diffusive {n : ℕ → ℕ} {z : ℕ → ℤ} {t x : ℝ} (ht : 0 < t)
    (hn : Tendsto (fun N : ℕ ↦ (n N : ℝ) / N) atTop (𝓝 t))
    (hz : Tendsto (fun N : ℕ ↦ (z N : ℝ) / Real.sqrt N) atTop (𝓝 x))
    (hpar : ∀ᶠ N in atTop, Even ((n N : ℤ) + z N)) :
    Tendsto (fun N : ℕ ↦ (Real.sqrt N / 2) * simpleWalkMass (n N) (z N)) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (2 * t)))) := by
  let k := fun N ↦ positiveStepCount (n N) (z N)
  let l := fun N ↦ negativeStepCount (n N) (z N)
  have hcast : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsteps : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := hcast.num ht hn
  obtain ⟨hr, hquad⟩ := tendsto_walk_displacement_ratios ht hn hz
  have hcounts : ∀ᶠ N in atTop, 0 < k N ∧ 0 < l N ∧ k N + l N = n N ∧ (k N : ℤ) - l N = z N :=
    walkCounts_eventually hsteps hr hpar
  obtain ⟨hk, hl⟩ := walkCounts_ratios hsteps hr hpar
  have hkTop : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp (hsteps.num (by norm_num) hk)
  have hlTop : Tendsto l atTop atTop := tendsto_natCast_atTop_iff.mp (hsteps.num (by norm_num) hl)
  have hnTop : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.mp hsteps
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hstirling : Tendsto (fun N ↦ Stirling.stirlingSeq (n N) /
      (Stirling.stirlingSeq (k N) * Stirling.stirlingSeq (l N))) atTop (𝓝 ((Real.sqrt Real.pi)⁻¹)) := by
    have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hnTop).div
      ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkTop).mul (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hlTop))
      (mul_ne_zero hπ.ne' hπ.ne')
    have hvalue : Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) = (Real.sqrt Real.pi)⁻¹ := by
      field_simp [hπ.ne']
    rw [hvalue] at h
    exact h
  have htime : Tendsto (fun N : ℕ ↦ (N : ℝ) / n N) atTop (𝓝 t⁻¹) := by
    simpa only [inv_div] using hn.inv₀ ht.ne'
  have hprefactor : Tendsto (fun N : ℕ ↦ Real.sqrt ((N : ℝ) / n N) * Real.sqrt 2 /
      (2 * Real.sqrt (2 * (k N : ℝ) / n N) * Real.sqrt (2 * (l N : ℝ) / n N))) atTop
      (𝓝 (Real.sqrt t⁻¹ * Real.sqrt 2 / 2)) := by
    have h := (htime.sqrt.mul (tendsto_const_nhds (x := Real.sqrt 2))).div
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (sqrt_double_ratio hk) |>.mul (sqrt_double_ratio hl))
      (by simp)
    change Tendsto (fun N : ℕ ↦ Real.sqrt ((N : ℝ) / n N) * Real.sqrt 2 /
      (2 * Real.sqrt (2 * (k N : ℝ) / n N) * Real.sqrt (2 * (l N : ℝ) / n N))) atTop _ at h
    simpa only [mul_one] using h
  have hentropy := tendsto_mul_entropy hr (Eventually.of_forall fun N ↦ Nat.cast_nonneg (n N)) hquad
  have hexp : Tendsto (fun N ↦ Real.exp (-(n N : ℝ) * entropy ((z N : ℝ) / n N))) atTop
      (𝓝 (Real.exp (-x ^ 2 / (2 * t)))) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hentropy.neg
    have hre : -(x ^ 2 / t / 2) = -x ^ 2 / (2 * t) := by ring
    simpa only [Function.comp_def, neg_mul, hre] using h
  have hfac : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt t⁻¹ * Real.sqrt 2 / 2) =
      (Real.sqrt (2 * Real.pi * t))⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h₂ : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    have htroot : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    field_simp [hπ.ne', h₂, htroot]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlimit := (hstirling.mul hprefactor).mul hexp
  rw [hfac] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [hcounts] with N hcount
  obtain ⟨hkN, hlN, hsum, hdiff⟩ := hcount
  have hdisp : 2 * (k N : ℤ) - n N = z N := by omega
  have hdiffR : (k N : ℝ) - l N = z N := by exact_mod_cast hdiff
  have hmass : simpleWalkMass (n N) (z N) =
      Stirling.stirlingSeq (n N) / (Stirling.stirlingSeq (k N) * Stirling.stirlingSeq (l N)) *
        (Real.sqrt (2 * (n N : ℝ)) / (Real.sqrt (2 * (k N : ℝ)) * Real.sqrt (2 * (l N : ℝ)))) *
        Real.exp (-(n N : ℝ) * entropy ((z N : ℝ) / n N)) := by
    have h := choose_mass_stirling (k N) (l N) hkN hlN
    rw [hsum, hdiffR] at h
    rw [← hdisp, simpleWalkMass_eq_choose]
    rw [← hdisp] at h
    exact h
  have hnN : 0 < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  rw [hmass, ← scaled_sqrt_ratio (Nat.cast_nonneg N) hnN (by exact_mod_cast hkN) (by exact_mod_cast hlN)]
  ring

end HalfSpaceKPZ.Polymer
