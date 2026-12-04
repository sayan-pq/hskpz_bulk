module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time-simplex integrals for the heat-kernel chaos -/

public section

open MeasureTheory Set

namespace HalfSpaceKPZ

/-- The real Beta integrand is integrable on an interval of positive length. -/
theorem integrableOn_rpow_mul_sub_rpow {a b T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : 0 < T) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (T - u) ^ (b - 1)) (Ioo 0 T) := by
  have hmid : (0 : ℝ) ≤ T / 2 := by positivity
  have ha' : -1 < a - 1 := by linarith
  have hb' : -1 < b - 1 := by linarith
  have hleft : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1) * (T - u) ^ (b - 1))
      volume 0 (T / 2) := by
    apply (intervalIntegral.intervalIntegrable_rpow' ha').mul_continuousOn
    rw [uIcc_of_le hmid]
    apply continuousOn_of_forall_continuousAt
    intro u hu
    apply (continuous_const.sub continuous_id).continuousAt.rpow_const
    exact Or.inl (show T - u ≠ 0 by linarith [hu.2])
  have hright : IntervalIntegrable (fun u : ℝ ↦ u ^ (b - 1) * (T - u) ^ (a - 1))
      volume 0 (T / 2) := by
    apply (intervalIntegral.intervalIntegrable_rpow' hb').mul_continuousOn
    rw [uIcc_of_le hmid]
    apply continuousOn_of_forall_continuousAt
    intro u hu
    apply (continuous_const.sub continuous_id).continuousAt.rpow_const
    exact Or.inl (show T - u ≠ 0 by linarith [hu.2])
  have hright' := hright.symm.comp_sub_left T
  have hflip : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1) * (T - u) ^ (b - 1))
      volume (T / 2) T := by
    convert hright' using 1
    · funext u
      rw [sub_sub_cancel, mul_comm]
    · ring
    · ring
  have h := intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le |>.mp (hleft.trans hflip)
  simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using h

/-- The real Beta integral on an interval of length `T`. -/
theorem integral_rpow_mul_sub_rpow {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    (∫ u in Ioo (0 : ℝ) T, u ^ (a - 1) * (T - u) ^ (b - 1)) =
      T ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have h := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hT
  rw [intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hb)] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ u in Ioo (0 : ℝ) T, (u : ℂ) ^ ((a : ℂ) - 1) * ((T : ℂ) - u) ^ ((b : ℂ) - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      change ((u ^ (a - 1) * (T - u) ^ (b - 1) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
        Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le)]
      push_cast
      rfl
    _ = _ := by
      rw [h]
      push_cast
      rw [Complex.ofReal_cpow hT.le, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        ← Complex.ofReal_add, Complex.Gamma_ofReal]
      push_cast
      rfl

/-- The iterated time-simplex integral of gap powers. Each input `a` contributes
one gap with exponent `a - 1`. The final gap has parameter `b`. -/
@[expose] noncomputable def timeGapIntegral (b : ℝ) : List ℝ → ℝ → ℝ
  | [], T => T ^ (b - 1)
  | a :: as, T => ∫ u in Ioo (0 : ℝ) T, u ^ (a - 1) * timeGapIntegral b as (T - u)

/-- The Gamma quotient for the iterated time-simplex integral. -/
theorem timeGapIntegral_eq {b : ℝ} (hb : 0 < b) (as : List ℝ)
    (has : ∀ a ∈ as, 0 < a) {T : ℝ} (hT : 0 < T) :
    timeGapIntegral b as T =
      T ^ (as.sum + b - 1) * ((as.map Real.Gamma).prod * Real.Gamma b / Real.Gamma (as.sum + b)) := by
  induction as generalizing T with
  | nil =>
    simp only [timeGapIntegral, List.map_nil, List.prod_nil, List.sum_nil, zero_add, one_mul,
      div_self (Real.Gamma_pos_of_pos hb).ne', mul_one]
  | cons a as ih =>
    have ha := has a (List.mem_cons_self ..)
    have hpos (x) (hx : x ∈ as) := has x (List.mem_cons_of_mem a hx)
    have hsum : 0 ≤ as.sum := List.sum_nonneg fun x hx ↦ (hpos x hx).le
    have hsumB : 0 < as.sum + b := add_pos_of_nonneg_of_pos hsum hb
    let C := (as.map Real.Gamma).prod * Real.Gamma b / Real.Gamma (as.sum + b)
    simp only [timeGapIntegral, List.sum_cons, List.map_cons, List.prod_cons]
    calc
      _ = ∫ u in Ioo (0 : ℝ) T, C * (u ^ (a - 1) * (T - u) ^ (as.sum + b - 1)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u hu
        change u ^ (a - 1) * timeGapIntegral b as (T - u) = _
        rw [ih hpos (sub_pos.mpr hu.2)]
        change u ^ (a - 1) * ((T - u) ^ (as.sum + b - 1) * C) = _
        ring
      _ = _ := by
        rw [integral_const_mul, integral_rpow_mul_sub_rpow ha hsumB hT,
          ← add_assoc a as.sum b]
        dsimp only [C]
        have h₁ := (Real.Gamma_pos_of_pos hsumB).ne'
        have h₂ := (Real.Gamma_pos_of_pos (add_pos ha hsumB)).ne'
        rw [← add_assoc a as.sum b] at h₂
        field_simp

/-- The explicit time factor when each gap has the heat kernel's square-root singularity. -/
theorem timeGapIntegral_half_eq (n : ℕ) {T : ℝ} (hT : 0 < T) :
    timeGapIntegral (1 / 2) (List.replicate n (1 / 2)) T =
      T ^ (((n : ℝ) + 1) / 2 - 1) *
        (Real.Gamma (1 / 2) ^ (n + 1) / Real.Gamma (((n : ℝ) + 1) / 2)) := by
  rw [timeGapIntegral_eq (by norm_num : (0 : ℝ) < 1 / 2) _ (by simp) hT]
  simp only [List.sum_replicate, List.map_replicate, List.prod_replicate, nsmul_eq_mul, pow_succ]
  have hsum : (n : ℝ) * (1 / 2) + 1 / 2 = ((n : ℝ) + 1) / 2 := by ring
  rw [hsum]

private theorem summable_pow_div_Gamma_add {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) :
    Summable (fun n : ℕ ↦ C ^ n / Real.Gamma ((n : ℝ) + a)) := by
  let f (n : ℕ) := C ^ n / Real.Gamma ((n : ℝ) + a)
  have hpos (n : ℕ) : 0 < (n : ℝ) + a := by positivity
  have hnonneg (n : ℕ) : 0 ≤ f n :=
    div_nonneg (pow_nonneg hC _) (Real.Gamma_pos_of_pos (hpos n)).le
  have hratio (n : ℕ) : f (n + 1) = C / ((n : ℝ) + a) * f n := by
    simp only [f, pow_succ, Nat.cast_add, Nat.cast_one]
    rw [add_right_comm (n : ℝ) 1 a, Real.Gamma_add_one (hpos n).ne']
    have hg := (Real.Gamma_pos_of_pos (hpos n)).ne'
    field_simp [(hpos n).ne']
  change Summable f
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg (n + 1)), abs_of_nonneg (hnonneg n)]
  rw [hratio]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (hpos n)).2 ?_) (hnonneg n)
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The Gamma denominators in the time-simplex bound dominate any fixed geometric factor. -/
theorem summable_pow_div_Gamma_half_add (C : ℝ) (hC : 0 ≤ C) {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℕ ↦ C ^ n / Real.Gamma ((n : ℝ) / 2 + b)) := by
  let e : Fin 2 × ℕ ≃ ℕ := (Equiv.prodComm _ _).trans (Nat.divModEquiv 2).symm
  let g (p : Fin 2 × ℕ) : ℝ := C ^ (p.2 * 2 + (p.1 : ℕ)) /
    Real.Gamma ((↑(p.2 * 2 + (p.1 : ℕ)) : ℝ) / 2 + b)
  apply (e.summable_iff (f := fun n : ℕ ↦ C ^ n / Real.Gamma ((n : ℝ) / 2 + b))).1
  change Summable g
  refine (summable_prod_of_nonneg (fun p ↦ div_nonneg (pow_nonneg hC _) ?_)).2 ⟨?_, Summable.of_finite⟩
  · exact (Real.Gamma_pos_of_pos (by positivity)).le
  · intro i
    let a := ((i : ℕ) : ℝ) / 2 + b
    have h : (fun n : ℕ ↦ g (i, n)) = fun n : ℕ ↦ C ^ (i : ℕ) * ((C ^ 2) ^ n /
        Real.Gamma ((n : ℝ) + a)) := by
      funext n
      have harg : (↑(n * 2 + (i : ℕ)) : ℝ) / 2 + b = (n : ℝ) + a := by
        dsimp only [a]
        push_cast
        ring
      simp only [g, harg, pow_add]
      rw [Nat.mul_comm n 2, pow_mul, mul_comm ((C ^ 2) ^ n), mul_div_assoc]
    rw [h]
    exact (summable_pow_div_Gamma_add (sq_nonneg C) (by dsimp [a]; positivity)).mul_left _

theorem summable_pow_div_Gamma_half (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun n : ℕ ↦ C ^ n / Real.Gamma (((n : ℝ) + 1) / 2)) := by
  simpa only [add_div] using summable_pow_div_Gamma_half_add C hC (by norm_num : (0 : ℝ) < 1 / 2)

/-- The simplex factor with the final gap exponent allowed to differ from the
other gap exponents. -/
theorem timeGapIntegral_replicate_half_eq {b T : ℝ} (hb : 0 < b) (hT : 0 < T) (n : ℕ) :
    timeGapIntegral b (List.replicate n (1 / 2)) T =
      T ^ ((n : ℝ) / 2 + b - 1) *
        (Real.Gamma (1 / 2) ^ n * Real.Gamma b / Real.Gamma ((n : ℝ) / 2 + b)) := by
  rw [timeGapIntegral_eq hb _ (by simp) hT]
  simp only [List.sum_replicate, List.map_replicate, List.prod_replicate, nsmul_eq_mul, mul_one_div]

/-- The time-simplex weights remain summable when the terminal gap has any
integrable power singularity of the form \`u ^ (b - 1)\`. -/
theorem summable_pow_mul_timeGapIntegral_replicate_half (C : ℝ) (hC : 0 ≤ C) {b T : ℝ}
    (hb : 0 < b) (hT : 0 < T) :
    Summable (fun n : ℕ ↦ C ^ n * timeGapIntegral b (List.replicate n (1 / 2)) T) := by
  let g := Real.Gamma (1 / 2)
  have hg : 0 < g := Real.Gamma_pos_of_pos (by norm_num)
  have hs : Summable (fun n : ℕ ↦ (T ^ (b - 1) * Real.Gamma b) *
      ((C * T ^ (1 / 2 : ℝ) * g) ^ n / Real.Gamma ((n : ℝ) / 2 + b))) :=
    (summable_pow_div_Gamma_half_add _ (by positivity) hb).mul_left _
  apply hs.congr
  intro n
  have hexp : (n : ℝ) / 2 + b - 1 = (1 / 2 : ℝ) * (n : ℝ) + (b - 1) := by ring
  rw [timeGapIntegral_replicate_half_eq hb hT, hexp, Real.rpow_add hT, Real.rpow_mul_natCast hT.le,
    mul_pow, mul_pow]
  dsimp only [g]
  ring

/-- The time-simplex weights are summable after multiplication by any nonnegative
geometric factor, as required for the squared chaos estimates. -/
theorem summable_pow_mul_timeGapIntegral_half (C : ℝ) (hC : 0 ≤ C) {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℕ ↦ C ^ n * timeGapIntegral (1 / 2) (List.replicate n (1 / 2)) T) :=
  summable_pow_mul_timeGapIntegral_replicate_half C hC (by norm_num) hT

end HalfSpaceKPZ
