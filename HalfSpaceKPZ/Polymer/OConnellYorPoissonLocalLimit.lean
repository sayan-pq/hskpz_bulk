module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonBridgeMass
public import HalfSpaceKPZ.Heat.Kernels
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Diffusive local limit for Poisson count atoms -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem abs_log_one_add_sub_quad_le {u : ℝ} (hu : |u| ≤ 1/2) :
    |Real.log (1+u)-u+u^2/2| ≤ 2*|u|^3 := by
  have hu' : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) hu' 2
  have h' : |Real.log (1+u)-u+u^2/2| ≤ |u|^3/(1-|u|) := by
    convert h using 1
    · congr 1
      norm_num [Finset.sum_range_succ]
      ring
    · simp
  refine h'.trans ((div_le_iff₀ (by linarith : 0 < 1-|u|)).mpr ?_)
  have h₀ : 0 ≤ |u| ^ 3 := by positivity
  nlinarith [mul_nonneg h₀ (show 0 ≤ 1-2*|u| by linarith)]

private theorem tendsto_poisson_exponent {u a : ℕ → ℝ} {v : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (ha : ∀ N, 0 ≤ a N)
    (hquad : Tendsto (fun N ↦ a N*u N^2) atTop (𝓝 v)) :
    Tendsto (fun N ↦ a N*(Real.log (1+u N)-u N)) atTop (𝓝 (-v/2)) := by
  have huabs : Tendsto (fun N ↦ |u N|) atTop (𝓝 0) := by simpa using hu.abs
  have hUpper : Tendsto (fun N ↦ 2*(a N*u N^2)*|u N|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hquad).mul huabs
  have hErr : Tendsto (fun N ↦ a N*(Real.log (1+u N)-u N+u N^2/2)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (g0 := hUpper)
    filter_upwards [huabs.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with N hN
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (ha N)]
    calc
      _ ≤ a N*(2*|u N|^3) :=
        mul_le_mul_of_nonneg_left (abs_log_one_add_sub_quad_le hN.le) (ha N)
      _ = _ := by rw [pow_succ,sq_abs]; ring
  convert hErr.sub (hquad.div_const 2) using 1
  · ext N; ring
  · ring

private theorem poissonMeasure_real_singleton_eq_stirling {r : ℝ≥0} (hr : 0 < r)
    {k : ℕ} (hk : 0 < k) :
    (poissonMeasure r).real {k} =
      Real.exp ((k:ℝ)*(Real.log (1+((r:ℝ)-k)/k)-((r:ℝ)-k)/k)) /
        (Stirling.stirlingSeq k*√(2*(k:ℝ))) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hR : 1+((r:ℝ)-k)/k = (r:ℝ)/k := by field_simp; ring
  have hE : (k:ℝ)*(Real.log ((r:ℝ)/k)-((r:ℝ)-k)/k) =
      (k:ℝ)*Real.log ((r:ℝ)/k)+k-r := by
    field_simp
    ring
  have hExp : Real.exp ((k:ℝ)*Real.log ((r:ℝ)/k)+k-r) =
      ((r:ℝ)/k)^k * Real.exp k * Real.exp (-(r:ℝ)) := by
    rw [Real.exp_sub,Real.exp_add,Real.exp_natCast_mul,Real.exp_log (div_pos (show 0 < (r:ℝ) from hr) hk'),
      Real.exp_neg,div_eq_mul_inv]
  rw [hR,hE,hExp,poissonMeasure_real_singleton,Stirling.stirlingSeq]
  have hS : √(2*(k:ℝ)) ≠ 0 := by positivity
  have hkP : (k:ℝ)^k ≠ 0 := by positivity
  rw [div_pow,div_pow,← Real.exp_natCast_mul,mul_one]
  field_simp [hS,hkP]

private theorem tendsto_relative_poisson_shift {k : ℕ → ℕ} {r : ℕ → ℝ} {a x : ℝ} (ha : 0 < a)
    (hk : Tendsto (fun N : ℕ ↦ (k N : ℝ)/N) atTop (𝓝 a))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-r N)/√(N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦ (r N-k N)/k N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (k N:ℝ)*((r N-k N)/k N)^2) atTop (𝓝 (x^2/a)) := by
  have hCast : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hkTop := hCast.num ha hk
  have hInv : Tendsto (fun N : ℕ ↦ (√(N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hCast)
  constructor
  · have h := (hx.neg.div hk ha.ne').mul hInv
    have hLim : Tendsto (fun N : ℕ ↦ (-(((k N:ℝ)-r N)/√(N:ℝ)) /
        ((k N:ℝ)/N))*(√(N:ℝ))⁻¹) atTop (𝓝 0) := by simpa only [mul_zero,Pi.div_apply] using h
    apply hLim.congr'
    filter_upwards [hCast.eventually_gt_atTop 0,hkTop.eventually_gt_atTop 0] with N hN hkN
    have hS : √(N:ℝ) ≠ 0 := by positivity
    have hSq := Real.sq_sqrt hN.le
    have hOne : (N:ℝ)/(√(N:ℝ))^2 = 1 := by rw [hSq,div_self hN.ne']
    calc
      _ = ((r N-k N)/k N)*((N:ℝ)/(√(N:ℝ))^2) := by
        field_simp [hS,hN.ne',hkN.ne']
        ring
      _ = _ := by rw [hOne,mul_one]
  · apply ((hx.pow 2).div hk ha.ne').congr'
    filter_upwards [hCast.eventually_gt_atTop 0,hkTop.eventually_gt_atTop 0] with N hN hkN
    have hS : √(N:ℝ) ≠ 0 := by positivity
    have hSq := Real.sq_sqrt hN.le
    have hEq : ((k N:ℝ)-r N)^2 = (r N-(k N:ℝ))^2 := by ring
    change ((((k N:ℝ)-r N)/√(N:ℝ))^2)/((k N:ℝ)/N) =
      (k N:ℝ)*((r N-k N)/k N)^2
    rw [div_pow,hSq,hEq]
    field_simp [hN.ne',hkN.ne']

/-- Poisson atoms with moving rates have the same heat-kernel local limit
at a finite diffusive displacement from their actual centers. -/
theorem tendsto_sqrt_mul_poissonMeasure_real_singleton_varyingRate
    {k : ℕ → ℕ} {r : ℕ → ℝ≥0} {a x : ℝ} (ha : 0 < a)
    (hr : Tendsto (fun N : ℕ ↦ (r N:ℝ)/N) atTop (𝓝 a))
    (hk : Tendsto (fun N : ℕ ↦ (k N : ℝ)/N) atTop (𝓝 a))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(r N:ℝ))/√(N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦ √(N:ℝ)*(poissonMeasure (r N)).real {k N})
      atTop (𝓝 (heatKernel a.toNNReal x)) := by
  have hCast : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hkTop := hCast.num ha hk
  have hkNat := tendsto_natCast_atTop_iff.mp hkTop
  obtain ⟨hU,hQuad⟩ := tendsto_relative_poisson_shift ha hk hx
  have hEE := tendsto_poisson_exponent hU (fun N ↦ Nat.cast_nonneg (k N)) hQuad
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp hEE
  have hSqrt : Tendsto (fun N : ℕ ↦ √(2*((k N:ℝ)/N))) atTop (𝓝 (√(2*a))) :=
    ((tendsto_const_nhds (x := (2:ℝ))).mul hk).sqrt
  have hSt := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkNat
  have hDen : √Real.pi * √(2*a) ≠ 0 := by positivity
  have hLim := (hSt.mul hSqrt).inv₀ hDen |>.mul hExp
  have hNorm : (√Real.pi * √(2*a))⁻¹ * Real.exp (-(x^2/a)/2) =
      heatKernel a.toNNReal x := by
    rw [heatKernel_apply,Real.coe_toNNReal _ ha.le,← Real.sqrt_mul Real.pi_pos.le]
    rw [show Real.pi*(2*a) = 2*Real.pi*a by ring]
    congr 1
    ring
  rw [hNorm] at hLim
  refine hLim.congr' ?_
  filter_upwards [hCast.eventually_gt_atTop 0,hkTop.eventually_gt_atTop 0,
    (hCast.num ha hr).eventually_gt_atTop 0] with N hN hkN hP
  have hk' : 0 < k N := Nat.cast_pos.mp hkN
  have hRatio : √(2*((k N:ℝ)/N)) = √(2*(k N:ℝ))/√(N:ℝ) := by
    rw [← mul_div_assoc,Real.sqrt_div (by positivity)]
  rw [poissonMeasure_real_singleton_eq_stirling (by exact_mod_cast hP) hk']
  dsimp only [Function.comp_apply,Pi.mul_apply]
  rw [hRatio]
  have hS : √(N:ℝ) ≠ 0 := by positivity
  have hK : √(2*(k N:ℝ)) ≠ 0 := by positivity
  have hSt' : Stirling.stirlingSeq (k N) ≠ 0 := by
    exact ((Real.sqrt_pos.2 Real.pi_pos).trans_le (Stirling.sqrt_pi_le_stirlingSeq hk'.ne')).ne'
  field_simp [hS,hK,hSt']

/-- A Poisson atom at finite diffusive displacement, with rate `N*a`,
converges to the full-space heat kernel with variance `a`. -/
theorem tendsto_sqrt_mul_poissonMeasure_real_singleton {k : ℕ → ℕ} {a x : ℝ} (ha : 0 < a)
    (hk : Tendsto (fun N : ℕ ↦ (k N : ℝ)/N) atTop (𝓝 a))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*a)/√(N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦ √(N:ℝ)*(poissonMeasure (((N:ℝ)*a).toNNReal)).real {k N})
      atTop (𝓝 (heatKernel a.toNNReal x)) := by
  refine tendsto_sqrt_mul_poissonMeasure_real_singleton_varyingRate ha ?_ hk ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    rw [Real.coe_toNNReal _ (mul_nonneg hN'.le ha.le)]
    field_simp
  · simpa only [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) ha.le)] using hx

/-- The cut mass of a bridge with `m` jumps before the cut and `n` after. -/
@[expose] noncomputable def oyBinomialBridgeMass (m n : ℕ) (q t : ℝ) : ℝ :=
  ((m+n).choose m:ℝ)*(q/t)^m*((t-q)/t)^n

/-- Conditioning the two split Poisson counts on their sum gives precisely
the binomial bridge mass, at any positive Poisson intensity. -/
theorem oyBinomialBridgeMass_mul_poisson (m n : ℕ) {N q t : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hqt : q < t) :
    oyBinomialBridgeMass m n q t*(poissonMeasure (N*t).toNNReal).real {m+n} =
      (poissonMeasure (N*q).toNNReal).real {m}*(poissonMeasure (N*(t-q)).toNNReal).real {n} := by
  have ht := hq.trans hqt
  have hF : (m.factorial:ℝ)*(n.factorial:ℝ) ≠ 0 := by positivity
  have hChoose : ((m+n).choose m:ℝ) = ((m+n).factorial:ℝ)/((m.factorial:ℝ)*(n.factorial:ℝ)) := by
    apply (eq_div_iff hF).mpr
    rw [← mul_assoc]
    have h := Nat.choose_mul_factorial_mul_factorial (n := m+n) (k := m) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  simp only [oyBinomialBridgeMass,poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (mul_nonneg hN.le ht.le),Real.coe_toNNReal _ (mul_nonneg hN.le hq.le),
    Real.coe_toNNReal _ (mul_nonneg hN.le (sub_nonneg.mpr hqt.le))]
  rw [hChoose,pow_add,div_pow,div_pow,mul_pow,mul_pow,mul_pow,mul_pow]
  have he : Real.exp (-(N*q))*Real.exp (-(N*(t-q))) = Real.exp (-(N*t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hf (j : ℕ) : (j.factorial:ℝ) ≠ 0 := by positivity
  have htₘ : t^m ≠ 0 := pow_ne_zero _ ht.ne'
  have htₙ : t^n ≠ 0 := pow_ne_zero _ ht.ne'
  calc
    _ = Real.exp (-(N*t))*(N^m*q^m*(N^n*(t-q)^n)/((m.factorial:ℝ)*(n.factorial:ℝ))) := by
      field_simp [hf m,hf n,hf (m+n),htₘ,htₙ]
    _ = _ := by rw [← he]; ring

/-- At a fixed interior cut the diffusive binomial bridge atom converges
to the Gaussian bridge density, expressed by the two heat kernels over
the endpoint heat kernel. -/
theorem tendsto_sqrt_mul_oyBinomialBridgeMass {m n : ℕ → ℕ} {q t x y : ℝ}
    (hq : 0 < q) (hqt : q < t)
    (hm : Tendsto (fun N : ℕ ↦ (m N:ℝ)/N) atTop (𝓝 q))
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/N) atTop (𝓝 (t-q)))
    (hmd : Tendsto (fun N : ℕ ↦ ((m N:ℝ)-(N:ℝ)*q)/√(N:ℝ)) atTop (𝓝 x))
    (hnd : Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(N:ℝ)*(t-q))/√(N:ℝ)) atTop (𝓝 y)) :
    Tendsto (fun N : ℕ ↦ √(N:ℝ)*oyBinomialBridgeMass (m N) (n N) q t) atTop
      (𝓝 (heatKernel q.toNNReal x*heatKernel (t-q).toNNReal y/heatKernel t.toNNReal (x+y))) := by
  have ht := hq.trans hqt
  have hb : 0 < t-q := sub_pos.mpr hqt
  have hsum : Tendsto (fun N : ℕ ↦ ((m N+n N:ℕ):ℝ)/N) atTop (𝓝 t) := by
    have he : q+(t-q) = t := by ring
    simpa only [Nat.cast_add,add_div,he] using hm.add hn
  have hsumd : Tendsto (fun N : ℕ ↦ (((m N+n N:ℕ):ℝ)-(N:ℝ)*t)/√(N:ℝ))
      atTop (𝓝 (x+y)) := by
    convert hmd.add hnd using 1
    ext N
    push_cast
    ring
  have hDen : heatKernel t.toNNReal (x+y) ≠ 0 :=
    (heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' _).ne'
  have hL := ((tendsto_sqrt_mul_poissonMeasure_real_singleton hq hm hmd).mul
    (tendsto_sqrt_mul_poissonMeasure_real_singleton hb hn hnd)).div
    (tendsto_sqrt_mul_poissonMeasure_real_singleton ht hsum hsumd) hDen
  refine hL.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0] with N hN
  let D := (poissonMeasure ((N:ℝ)*t).toNNReal).real {m N+n N}
  have hD : D ≠ 0 := by
    dsimp only [D]
    rw [poissonMeasure_real_singleton,Real.coe_toNNReal _ (mul_pos hN ht).le]
    positivity
  have hS : √(N:ℝ) ≠ 0 := by positivity
  have he := oyBinomialBridgeMass_mul_poisson (m N) (n N) hN hq hqt
  change ((√(N:ℝ)*(poissonMeasure ((N:ℝ)*q).toNNReal).real {m N})*
    (√(N:ℝ)*(poissonMeasure ((N:ℝ)*(t-q)).toNNReal).real {n N}))/(√(N:ℝ)*D) =
    √(N:ℝ)*oyBinomialBridgeMass (m N) (n N) q t
  rw [mul_mul_mul_comm,← he]
  change (√(N:ℝ)*√(N:ℝ))*(oyBinomialBridgeMass (m N) (n N) q t*D)/(√(N:ℝ)*D) = _
  field_simp [hD,hS]

end HalfSpaceKPZ.Polymer
