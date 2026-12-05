module

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar bounds for the discrete boundary overlap renewal sum -/

public section

open Real Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def harmonicSum (m : ℕ) : ℝ :=
  ∑ d ∈ Finset.range m, 1 / ((d : ℝ) + 1)

private theorem reciprocal_succ_le_log_sub (n : ℕ) (hn : 0 < n) :
    1 / ((n : ℝ) + 1) ≤ log ((n : ℝ) + 1) - log n := by
  let x := (n : ℝ)
  have hx : 0 < x := by
    change 0 < (n : ℝ)
    exact_mod_cast hn
  change 1 / (x + 1) ≤ log (x + 1) - log x
  have hx1 : 0 < x + 1 := by positivity
  calc
    _ ≤ 2 / (1 + 2 * x) := (div_le_div_iff₀ hx1 (by positivity)).2 (by linarith)
    _ = 2 * x⁻¹ / (x⁻¹ + 2) := by
      have hden : 0 < x⁻¹ + 2 := by positivity
      field_simp [hx.ne', hden.ne']
    _ ≤ log (1 + x⁻¹) := le_log_one_add_of_nonneg (by positivity)
    _ = _ := by
      rw [show 1 + x⁻¹ = (x + 1) / x by field_simp [hx.ne'], log_div hx1.ne' hx.ne']

theorem harmonicSum_le_one_add_log (m : ℕ) :
    harmonicSum m ≤ 1 + log (m : ℝ) := by
  induction m with
  | zero => simp [harmonicSum]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp [harmonicSum]
    · unfold harmonicSum at ih ⊢
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith [reciprocal_succ_le_log_sub n (Nat.pos_of_ne_zero hn)]

/-- An exponentially discounted bulk renewal sum over positive gaps is bounded uniformly
in the cutoff. The separate bound of one accounts for the first positive gap. -/
theorem discounted_bulkSum_le (M : ℕ) {b : ℝ} (hb : 0 < b) :
    (∑ d ∈ Finset.range M, exp (-(b * (d + 1 : ℕ))) / sqrt (d + 1 : ℕ)) ≤
      1 + sqrt (π / b) := by
  let f (x : ℝ) := exp (-(b * x)) / sqrt x
  have hf (x : ℝ) : 0 ≤ f x := div_nonneg (exp_pos _).le (sqrt_nonneg _)
  have hanti : AntitoneOn f (Ici (1 : ℝ)) := by
    intro x hx y _ hxy
    apply div_le_div₀ (exp_pos _).le
    · exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy hb.le))
    · exact sqrt_pos.2 (zero_lt_one.trans_le hx)
    · exact sqrt_le_sqrt hxy
  have hform (x : ℝ) (hx : 0 < x) : f x = x ^ ((1 / 2 : ℝ) - 1) * exp (-(b * x)) := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg hx.le, ← sqrt_eq_rpow]
    simp only [f, div_eq_mul_inv, mul_comm]
  have hInt : IntegrableOn f (Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1 / 2 : ℝ) - 1)
      (b := b) (by norm_num) (by norm_num) hb
    rw [IntegrableOn] at h ⊢
    apply h.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simpa only [rpow_one, neg_mul] using (hform x hx).symm
  have htotal : (∫ x in Ioi (0 : ℝ), f x) = sqrt (π / b) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ hform x hx),
      integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hb,
      ← sqrt_eq_rpow, Gamma_one_half_eq, ← sqrt_mul (by positivity : 0 ≤ 1 / b)]
    congr 1
    ring
  cases M with
  | zero => simp; positivity
  | succ m =>
    have htail := (hanti.mono (show Icc (1 : ℝ) (1 + m) ⊆ Ici 1 from Icc_subset_Ici_self)).sum_le_integral
    have htail' : (∫ x in (1 : ℝ)..1 + m, f x) ≤ ∫ x in Ioi (0 : ℝ), f x := by
      rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right (Nat.cast_nonneg m))]
      refine setIntegral_mono_set hInt ?_ ?_
      · exact Eventually.of_forall (fun x ↦ hf x)
      · exact (show Ioc (1 : ℝ) (1 + m) ⊆ Ioi 0 from fun _ hx ↦ zero_lt_one.trans hx.1).eventuallySubset
    have hfirst : f 1 ≤ 1 := by
      simp only [f, mul_one, sqrt_one, div_one]
      calc rexp (-b) ≤ rexp 0 := exp_le_exp.mpr (neg_nonpos.mpr hb.le)
           _ = 1 := exp_zero
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.cast_one]
    change (∑ d ∈ Finset.range m, f ((d + 1 + 1 : ℕ) : ℝ)) + f 1 ≤ _
    convert add_le_add ((htail.trans htail').trans_eq htotal) hfirst using 1
    · congr 1
      apply Finset.sum_congr rfl
      intro d _
      push_cast
      ring_nf
    · ring

/-- A longest gap carries at least the average duration. If the total duration is positive,
this gap can be bounded using the positive-duration Gaussian estimate. -/
theorem exists_longest_gap {k : ℕ} (d : Fin (k + 1) → ℕ) :
    ∃ e : Fin (k + 1), (∀ i, d i ≤ d e) ∧ (∑ i, d i) ≤ (k + 1) * d e := by
  obtain ⟨e, _, he⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have hmax (i : Fin (k + 1)) : d i ≤ d e := he i (Finset.mem_univ _)
  refine ⟨e, hmax, ?_⟩
  calc
    _ ≤ ∑ _i : Fin (k + 1), d e := Finset.sum_le_sum fun i _ ↦ hmax i
    _ = _ := by simp

/-- At fixed total length, the other gap lengths determine the length of a deleted gap. -/
theorem gapLengths_eq_of_skip {k M : ℕ} (e : Fin (k + 1))
    {a b : Fin (k + 1) → Fin (M + 1)}
    (hlen : (∑ i, (a i : ℕ)) = ∑ i, (b i : ℕ))
    (hskip : ∀ j : Fin k, a (e.succAbove j) = b (e.succAbove j)) : a = b := by
  have htail : (∑ j : Fin k, (a (e.succAbove j) : ℕ)) =
      ∑ j : Fin k, (b (e.succAbove j) : ℕ) := by simp only [hskip]
  rw [Fin.sum_univ_succAbove (fun i ↦ (a i : ℕ)) e,
    Fin.sum_univ_succAbove (fun i ↦ (b i : ℕ)) e, htail] at hlen
  funext i
  by_cases hi : i = e
  · subst i
    exact Fin.ext (Nat.add_right_cancel hlen)
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    exact hskip j

/-- After deleting a specified gap, a sum at fixed total duration is dominated by the
product of the unconstrained sums over the remaining gaps. This works for any cutoff and
any subset of the fixed-total gap configurations. -/
theorem sum_gapConfigurations_le {k M ℓ : ℕ} (e : Fin (k + 1))
    (S : Finset (Fin (k + 1) → Fin (M + 1))) (w : Fin k → Fin (M + 1) → ℝ)
    (hS : ∀ d ∈ S, (∑ i, (d i : ℕ)) = ℓ) (hw : ∀ i v, 0 ≤ w i v) :
    (∑ d ∈ S, ∏ i : Fin k, w i (d (e.succAbove i))) ≤ ∏ i : Fin k, ∑ v, w i v := by
  rw [Fintype.prod_sum]
  let skip (d : Fin (k + 1) → Fin (M + 1)) : Fin k → Fin (M + 1) := fun i ↦ d (e.succAbove i)
  have hinj : Set.InjOn skip ↑S := fun a ha b hb heq ↦
    gapLengths_eq_of_skip e ((hS a ha).trans (hS b hb).symm) (congrFun heq)
  calc
    _ = ∑ d ∈ S.image skip, ∏ i : Fin k, w i (d i) := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ Finset.prod_nonneg fun i _ ↦ hw i _)

/-- Summing the contribution over all durations costs at most one factor `k + 1` for
choosing a longest gap. The deleted gap itself is determined by the remaining lengths. -/
theorem sum_gapConfigurations_le_of_longest_with_caps {k M ℓ : ℕ}
    (S : Finset (Fin (k + 1) → Fin (M + 1))) (w : Fin (k + 1) → Fin k → Fin (M + 1) → ℝ)
    (mass : (Fin (k + 1) → Fin (M + 1)) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ d ∈ S, (∑ i, (d i : ℕ)) = ℓ) (hw : ∀ e i v, 0 ≤ w e i v)
    (hmass : ∀ d ∈ S, 0 ≤ mass d)
    (hbound : ∀ d ∈ S, ∀ e : Fin (k + 1), (∀ i, d i ≤ d e) →
      mass d ≤ C * ∏ i : Fin k, w e i (d (e.succAbove i))) :
    (∑ d ∈ S, mass d) ≤ ∑ e : Fin (k + 1), C * ∏ i : Fin k, ∑ v, w e i v := by
  classical
  let isLongest (d : Fin (k + 1) → Fin (M + 1)) (e : Fin (k + 1)) := ∀ i, d i ≤ d e
  have hsingle (d : Fin (k + 1) → Fin (M + 1)) (hd : d ∈ S) :
      mass d ≤ ∑ e : Fin (k + 1), if isLongest d e then mass d else 0 := by
    obtain ⟨e, he, _⟩ := exists_longest_gap (fun i ↦ (d i : ℕ))
    have he' : isLongest d e := fun i ↦ he i
    simpa only [ite_eq_left he'] using
      (Finset.single_le_sum (f := fun e ↦ if isLongest d e then mass d else 0)
        (fun k _ ↦ by split_ifs <;> simp [hmass d hd]) (Finset.mem_univ e))
  calc
    _ ≤ ∑ d ∈ S, ∑ e : Fin (k + 1), if isLongest d e then mass d else 0 :=
      Finset.sum_le_sum hsingle
    _ = ∑ e : Fin (k + 1), ∑ d ∈ S.filter (fun d ↦ isLongest d e), mass d := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ e : Fin (k + 1), C * ∏ i : Fin k, ∑ v, w e i v := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      calc
        _ ≤ ∑ d ∈ S.filter (fun d ↦ isLongest d e), C * ∏ i : Fin k, w e i (d (e.succAbove i)) :=
          Finset.sum_le_sum fun d hd ↦ hbound d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp hd).2
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_gapConfigurations_le e _ (w e) (fun d hd ↦ hS d (Finset.mem_filter.mp hd).1) (hw e)) hC

/-- For bulk and wall masses `b` and `w`, deleting the all-bulk choice leaves precisely
the difference of powers that appears in the marked renewal series. -/
theorem sum_bulk_wall_choices (k : ℕ) (b w : ℝ) :
    (∑ c ∈ (Finset.univ : Finset (Fin k → Bool)).erase (fun _ ↦ false),
      ∏ i : Fin k, if c i then w else b) = (b + w) ^ k - b ^ k := by
  classical
  let f (c : Fin k → Bool) := ∏ i : Fin k, if c i then w else b
  have h := Finset.sum_erase_add (s := Finset.univ) (f := f) (Finset.mem_univ (fun _ ↦ false))
  have hall : (∑ c : Fin k → Bool, f c) = (b + w) ^ k := by
    unfold f
    rw [← Fintype.prod_sum (fun (_ : Fin k) (t : Bool) ↦ if t then w else b)]
    simp [add_comm]
  change (∑ c ∈ (Finset.univ : Finset (Fin k → Bool)).erase (fun _ ↦ false), f c) = _
  rw [hall, show f (fun _ ↦ false) = b ^ k from by simp [f]] at h
  linarith

theorem one_wall_mark_power_bound {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (k : ℕ) :
    (b + w) ^ (k + 1) - b ^ (k + 1) ≤ w * ((k : ℝ) + 1) * (b + w) ^ k := by
  have hmax : max |b + w| |b| = b + w := by
    rw [abs_of_nonneg (add_nonneg hb hw), abs_of_nonneg hb, max_eq_left (le_add_of_nonneg_right hw)]
  calc
    _ ≤ |(b + w) ^ (k + 1) - b ^ (k + 1)| := le_abs_self _
    _ ≤ _ := by
      simpa only [hmax, add_sub_cancel_left, abs_of_nonneg hw, Nat.cast_succ,
        Nat.add_sub_cancel] using (abs_pow_sub_pow_le (a := b + w) (b := b) (n := k + 1))

/-- A polynomial loss from selecting a longest gap leaves a uniformly summable series.
The contribution of configurations with at least one wall mark is linear in its mass. -/
theorem marked_renewal_sum_le :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b w : ℝ, 0 ≤ b → 0 ≤ w → b + w ≤ 1 / 2 → ∀ m : ℕ,
      (∑ k ∈ Finset.range m,
        ((k : ℝ) + 2) ^ 2 * ((b + w) ^ (k + 1) - b ^ (k + 1))) ≤ D * w := by
  let H (k : ℕ) : ℝ := ((k : ℝ) + 2) ^ 3 * (1 / 2 : ℝ) ^ k
  have hH (k : ℕ) : 0 ≤ H k := by unfold H; positivity
  have hs : Summable H := by
    have hgeom := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 (r := 1 / 2)
      (by norm_num)
    have hshift := (summable_nat_add_iff 2).2 hgeom
    convert hshift.mul_right (4 : ℝ) using 1
    ext k
    simp only [H, Nat.cast_add, Nat.cast_ofNat, pow_add]
    ring
  refine ⟨∑' k, H k, tsum_nonneg hH, ?_⟩
  intro b w hb hw hsmall m
  have hterm (k : ℕ) :
      ((k : ℝ) + 2) ^ 2 * ((b + w) ^ (k + 1) - b ^ (k + 1)) ≤ H k * w := by
    calc
      _ ≤ ((k : ℝ) + 2) ^ 2 * (w * ((k : ℝ) + 1) * (b + w) ^ k) :=
        mul_le_mul_of_nonneg_left (one_wall_mark_power_bound hb hw k) (sq_nonneg _)
      _ ≤ ((k : ℝ) + 2) ^ 2 * (w * ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hw)
          (pow_le_pow_left₀ (add_nonneg hb hw) hsmall k) (by positivity) (by positivity)
      _ = H k * w := by unfold H; ring
  calc
    _ ≤ ∑ k ∈ Finset.range m, H k * w := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k ∈ Finset.range m, H k) * w := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ fun k _ ↦ hH k) hw

/-- A common cutoff-independent bound for the unrestricted and wall-required order sums. -/
theorem renewal_order_sum_le :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b w : ℝ, 0 ≤ b → 0 ≤ w → b + w ≤ 1 / 2 →
      ∀ (r : ℕ) (requireWall : Bool),
      (∑ k ∈ Finset.range r, ((k : ℝ) + 1) ^ 2 *
        (if requireWall then (b + w) ^ k - b ^ k else (b + w) ^ k)) ≤
          D * (if requireWall then w else 1) := by
  let F (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ k
  have hf (k : ℕ) : 0 ≤ F k := by unfold F; positivity
  have hF : Summable F := by
    have hgeom := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2) (by norm_num)
    have hshift := (summable_nat_add_iff 1).2 hgeom
    convert hshift.mul_right (2 : ℝ) using 1
    ext k
    simp only [F, Nat.cast_add, Nat.cast_one, pow_succ (1 / 2 : ℝ)]
    ring
  obtain ⟨G, hG, hwall⟩ := marked_renewal_sum_le
  refine ⟨(∑' k, F k) + G, add_nonneg (tsum_nonneg hf) hG, ?_⟩
  intro b w hb hw hsmall r requireWall
  cases requireWall
  · simp only [Bool.false_eq_true, ite_false, mul_one]
    calc
      _ ≤ ∑ k ∈ Finset.range r, F k := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hb hw) hsmall k) (sq_nonneg _)
      _ ≤ _ := (hF.sum_le_tsum _ fun k _ ↦ hf k).trans (le_add_of_nonneg_right hG)
  · simp only [ite_true]
    cases r with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using
        mul_nonneg (add_nonneg (tsum_nonneg hf) hG) hw
    | succ r =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, pow_zero, sub_self, mul_zero, add_zero, Nat.cast_succ,
        add_assoc, one_add_one_eq_two]
      exact (hwall b w hb hw hsmall r).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (tsum_nonneg hf)) hw)

/-- On a diffusive window the wall renewal mass is bounded by the logarithmic harmonic
estimate, uniformly in the duration cutoff. -/
theorem harmonicSum_le_diffusive_window {T : ℝ} (hT : 0 < T) {N ℓ : ℕ}
    (hN : 0 < N) (hℓ : 0 < ℓ) (hshort : (ℓ : ℝ) ≤ T * N) :
    harmonicSum ℓ ≤ 1 + log (T + 1) + log (N : ℝ) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlog := log_le_log hℓ' (hshort.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hN'.le))
  rw [log_mul (by positivity : 0 < T + 1).ne' hN'.ne'] at hlog
  linarith [harmonicSum_le_one_add_log ℓ]

theorem tendsto_log_div_sqrt_natCast :
    Tendsto (fun N : ℕ ↦ log (N : ℝ) / sqrt (N : ℝ)) atTop (𝓝 0) := by
  simpa only [sqrt_eq_rpow, Function.comp_def] using ((isLittleO_log_rpow_atTop (r := 1 / 2)
    (by norm_num)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)

/-- A single exponential discount works throughout the diffusive time window. The
bulk variance is at most `L/√N`, as is the wall variance. The latter still carries
its vanishing logarithmic factor after the discount is chosen. -/
theorem exists_diffusive_renewal_discount {C L T : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L) (hT : 0 < T) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ᶠ N : ℕ in atTop, 0 < N ∧
      ∀ (ℓ : ℕ), 0 < ℓ → (ℓ : ℝ) ≤ T * N → ∀ (b h : ℝ),
        b ≤ L / sqrt N → h ≤ L / sqrt N →
        let B := b * (1 + C * (1 + sqrt (π / (rate / (N : ℝ)))))
        let H := h * (1 + C * harmonicSum ℓ)
        B + H ≤ 1 / 2 ∧ H ≤ L * (1 + C * (1 + log (T + 1) + log N)) / sqrt N := by
  have hC' : 0 ≤ C := zero_le_one.trans hC
  let R := 1 + 8 * L * C
  have hR : 0 < R := by dsimp [R]; positivity
  let rate := π * R ^ 2
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have hratio : sqrt (π / rate) = R⁻¹ := by
    rw [show π / rate = (R ^ 2)⁻¹ by unfold rate; field_simp [pi_ne_zero, hR.ne'],
      sqrt_inv, sqrt_sq hR.le]
  have hconst : L * C * sqrt (π / rate) ≤ 1 / 8 := by
    rw [hratio, ← div_eq_mul_inv]
    apply (div_le_iff₀ hR).2
    unfold R
    linarith
  have hsqrt : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hbulk : Tendsto (fun N : ℕ ↦ L * (1 + C) / sqrt (N : ℝ)) atTop (𝓝 0) :=
    hsqrt.const_div_atTop _
  have hwall : Tendsto (fun N : ℕ ↦
      L * (1 + C * (1 + log (T + 1) + log N)) / sqrt N) atTop (𝓝 0) := by
    have hfixed := hsqrt.const_div_atTop (L * (1 + C * (1 + log (T + 1))))
    have hlog := tendsto_log_div_sqrt_natCast.const_mul (L * C)
    have heq (N : ℕ) : L * (1 + C * (1 + log (T + 1) + log N)) / sqrt N =
        L * (1 + C * (1 + log (T + 1))) / sqrt N + L * C * (log N / sqrt N) := by ring
    simpa only [heq, zero_add, mul_zero] using hfixed.add hlog
  refine ⟨rate, hrate, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hbulk.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num),
    hwall.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with N hN hbulk' hwall'
  refine ⟨hN, ?_⟩
  intro ℓ hℓ hshort b h hb hh B H
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < sqrt (N : ℝ) := sqrt_pos.2 hN'
  have heq : sqrt (π / (rate / (N : ℝ))) = sqrt (π / rate) * sqrt (N : ℝ) := by
    rw [show π / (rate / (N : ℝ)) = (π / rate) * N by field_simp [hrate.ne', hN'.ne'],
      sqrt_mul (by positivity)]
  have hB : B ≤ 1 / 4 := by
    unfold B
    calc
      _ ≤ (L / sqrt N) * (1 + C * (1 + sqrt (π / (rate / (N : ℝ))))) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = L * (1 + C) / sqrt N + L * C * sqrt (π / rate) := by
        rw [heq]
        field_simp [hs.ne']
        ring
      _ ≤ _ := by linarith
  have hH : H ≤ L * (1 + C * (1 + log (T + 1) + log N)) / sqrt N := by
    have hhs : 0 ≤ harmonicSum ℓ := by unfold harmonicSum; positivity
    unfold H
    calc
      _ ≤ (L / sqrt N) * (1 + C * harmonicSum ℓ) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ ≤ (L / sqrt N) * (1 + C * (1 + log (T + 1) + log N)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_left (harmonicSum_le_diffusive_window hT hN hℓ hshort) hC') 1)
          (by positivity)
      _ = _ := by ring
  exact ⟨by linarith [hH.trans hwall'], hH⟩

end HalfSpaceKPZ.Polymer
