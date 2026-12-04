module

public import HalfSpaceKPZ.Heat.Boundary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian bounds for the spatial and temporal derivatives -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

private theorem heatKernel_eq_mul_heatKernel_double {t : ℝ≥0} (ht : 0 < t) (z : ℝ) :
    heatKernel t z = √(2 : ℝ) * Real.exp (-(z ^ 2) / (4 * (t : ℝ))) * heatKernel (2 * t) z := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hroot : √(2 * Real.pi * (2 * (t : ℝ))) =
      √(2 : ℝ) * √(2 * Real.pi * (t : ℝ)) := by
    rw [show 2 * Real.pi * (2 * (t : ℝ)) = 2 * (2 * Real.pi * (t : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
  have hquad : -(z ^ 2) / (4 * (t : ℝ)) + -(z ^ 2) / (2 * (2 * (t : ℝ))) =
      -(z ^ 2) / (2 * (t : ℝ)) := by
    field_simp
    ring
  simp only [heatKernel_apply, NNReal.coe_mul, NNReal.coe_ofNat]
  rw [hroot, mul_inv]
  calc
    _ = (√(2 * Real.pi * (t : ℝ)))⁻¹ *
        (Real.exp (-(z ^ 2) / (4 * (t : ℝ))) * Real.exp (-(z ^ 2) / (2 * (2 * (t : ℝ))))) := by
      rw [← Real.exp_add, hquad]
    _ = (√(2 : ℝ) * (√(2 : ℝ))⁻¹) *
        ((√(2 * Real.pi * (t : ℝ)))⁻¹ *
          (Real.exp (-(z ^ 2) / (4 * (t : ℝ))) * Real.exp (-(z ^ 2) / (2 * (2 * (t : ℝ)))))) := by
      rw [mul_inv_cancel₀ (by positivity : √(2 : ℝ) ≠ 0), one_mul]
    _ = _ := by ring

/-- A Gaussian density is dominated by the density at twice the variance. -/
theorem heatKernel_le_mul_heatKernel_double {t : ℝ≥0} (ht : 0 < t) (z : ℝ) :
    heatKernel t z ≤ √(2 : ℝ) * heatKernel (2 * t) z := by
  rw [heatKernel_eq_mul_heatKernel_double ht]
  have hE : Real.exp (-(z ^ 2) / (4 * (t : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact mul_le_mul_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg 2))
    (heatKernel_nonneg _ _)

/-- The spatial derivative has one inverse square root of time in addition
to the Gaussian bound with enlarged variance. -/
theorem abs_deriv_heatKernel_le {t : ℝ≥0} (ht : 0 < t) (z : ℝ) :
    |-(z / (t : ℝ)) * heatKernel t z| ≤
      (√(2 : ℝ) / √(t : ℝ)) * heatKernel (2 * t) z := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  let q := |z| / √(t : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : q ^ 2 / 4 = z ^ 2 / (4 * (t : ℝ)) := by
    rw [show q ^ 2 = z ^ 2 / (t : ℝ) by
      rw [show q = |z| / √(t : ℝ) from rfl, div_pow, sq_abs, Real.sq_sqrt ht'.le]]
    ring
  have hqexp : q * Real.exp (-(q ^ 2 / 4)) ≤ 1 := by
    have h := Real.add_one_le_exp (q ^ 2 / 4)
    have hqle : q ≤ Real.exp (q ^ 2 / 4) := by
      nlinarith only [h, sq_nonneg (q - 2)]
    have hb := mul_le_mul_of_nonneg_right hqle (Real.exp_nonneg (-(q ^ 2 / 4)))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hb
  have hqdiv : |z| / (t : ℝ) = q / √(t : ℝ) := by
    rw [show q = |z| / √(t : ℝ) from rfl, div_div, Real.mul_self_sqrt ht'.le]
  rw [abs_mul, abs_neg, abs_div, abs_of_nonneg ht'.le, abs_of_nonneg (heatKernel_nonneg _ _),
    hqdiv, heatKernel_eq_mul_heatKernel_double ht]
  have hE : -(z ^ 2) / (4 * (t : ℝ)) = -(q ^ 2 / 4) := by rw [hq₂, neg_div]
  rw [hE]
  calc
    _ = (q * Real.exp (-(q ^ 2 / 4))) * ((√(2 : ℝ) / √(t : ℝ)) * heatKernel (2 * t) z) := by ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hqexp
        (mul_nonneg (by positivity) (heatKernel_nonneg _ _))

private theorem heatKernel_le_mul_shifted_double {t : ℝ≥0} (ht : 0 < t) (x y : ℝ) :
    heatKernel t y ≤ (√(2 : ℝ) * Real.exp ((y - x) ^ 2 / (2 * (t : ℝ)))) * heatKernel (2 * t) x := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hm : √(2 * Real.pi * (2 * (t : ℝ))) = √(2 : ℝ) * √(2 * Real.pi * (t : ℝ)) := by
    rw [show 2 * Real.pi * (2 * (t : ℝ)) = 2 * (2 * Real.pi * (t : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
  have hE : -y ^ 2 / (2 * (t : ℝ)) ≤
      (y - x) ^ 2 / (2 * (t : ℝ)) + -x ^ 2 / (4 * (t : ℝ)) := by
    rw [show (y - x) ^ 2 / (2 * (t : ℝ)) + -x ^ 2 / (4 * (t : ℝ)) =
      ((y - x) ^ 2 - x ^ 2 / 2) / (2 * (t : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (2 * y - x)]) (by positivity)
  simp only [heatKernel_apply, NNReal.coe_mul, NNReal.coe_ofNat, hm]
  rw [mul_inv, show 2 * (2 * (t : ℝ)) = 4 * (t : ℝ) by ring]
  calc
    _ ≤ (√(2 * Real.pi * (t : ℝ)))⁻¹ *
        Real.exp ((y - x) ^ 2 / (2 * (t : ℝ)) + -x ^ 2 / (4 * (t : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity)
    _ = _ := by
      rw [Real.exp_add]
      have h : √(2 : ℝ) * (√(2 : ℝ))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      linear_combination -h * ((√(2 * Real.pi * (t : ℝ)))⁻¹ *
        Real.exp ((y - x) ^ 2 / (2 * (t : ℝ))) * Real.exp (-x ^ 2 / (4 * (t : ℝ))))

/-- The spatial increment has a Gaussian bound with any Hölder exponent
between zero and one. The normalization is the diffusive scale. -/
theorem abs_heatKernel_sub_le {t : ℝ≥0} (ht : 0 < t) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (x y : ℝ) :
    |heatKernel t y - heatKernel t x| ≤ (2 * Real.exp 1) *
      (|y - x| / √(t : ℝ)) ^ θ * (heatKernel (4 * t) x + heatKernel (4 * t) y) := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hroot := Real.sqrt_pos.mpr ht'
  let K := 2 * Real.exp 1
  let d := |y - x| / √(t : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have htwice : 0 < 2 * t := by positivity
  have ht4 : 2 * (2 * t) = 4 * t := by ring
  have hK (z : ℝ) : heatKernel t z ≤ K * heatKernel (4 * t) z := by
    have h := (heatKernel_le_mul_heatKernel_double ht z).trans
      (mul_le_mul_of_nonneg_left (heatKernel_le_mul_heatKernel_double htwice z) (Real.sqrt_nonneg 2))
    rw [ht4, ← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    have he : 1 ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) he)
      (heatKernel_nonneg _ _))
  by_cases hn : d ≤ 1
  · have hdist : |y - x| ≤ √(t : ℝ) := (div_le_one hroot).mp hn
    have hDeriv (z : ℝ) (hz : z ∈ uIcc x y) :
        ‖deriv (heatKernel t) z‖ ≤ (K / √(t : ℝ)) * heatKernel (4 * t) x := by
      have hz' : |z - x| ≤ |y - x| := by
        rcases mem_uIcc.mp hz with h | h
        · rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
          linarith only [h.2]
        · rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
          linarith only [h.1]
      have hsquare : (z - x) ^ 2 ≤ (t : ℝ) := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hz'.trans hdist) 2
        rwa [sq_abs, Real.sq_sqrt ht'.le] at h
      have he : Real.exp ((z - x) ^ 2 / (2 * ((2 * t : ℝ≥0) : ℝ))) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ (by positivity), one_mul, NNReal.coe_mul, NNReal.coe_ofNat]
        linarith only [hsquare, ht']
      rw [Real.norm_eq_abs, (hasDerivAt_heatKernel t z).deriv]
      refine (abs_deriv_heatKernel_le ht z).trans ?_
      have hp := (heatKernel_le_mul_shifted_double htwice x z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 2))
          (heatKernel_nonneg _ _))
      rw [ht4] at hp
      refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
      have hscale : √(2 : ℝ) / √(t : ℝ) * (√(2 : ℝ) * Real.exp 1) = K / √(t : ℝ) := by
        have h₂ := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        dsimp only [K]
        linear_combination h₂ * (Real.exp 1 / √(t : ℝ))
      rw [← mul_assoc, hscale]
    have h := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hasDerivAt_heatKernel t z).differentiableAt) hDeriv
      (left_mem_uIcc : x ∈ uIcc x y) right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    refine h.trans ?_
    have hdθ : d ≤ d ^ θ :=
      (Real.rpow_one d).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge' hd hn hθ hθ₁)
    have hcalc : K / √(t : ℝ) * heatKernel (4 * t) x * |y - x| =
        K * d * heatKernel (4 * t) x := by dsimp [d]; ring
    rw [hcalc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdθ (by dsimp [K]; positivity))
      (le_add_of_nonneg_right (heatKernel_nonneg _ _)) (heatKernel_nonneg _ _)
      (by positivity)
  · have hdθ : 1 ≤ d ^ θ := Real.one_le_rpow (le_of_not_ge hn) hθ
    have hsum : 0 ≤ heatKernel (4 * t) x + heatKernel (4 * t) y :=
      add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
    calc
      _ ≤ heatKernel t y + heatKernel t x := by
        simpa only [abs_of_nonneg (heatKernel_nonneg t x), abs_of_nonneg (heatKernel_nonneg t y)]
          using abs_sub (heatKernel t y) (heatKernel t x)
      _ ≤ K * (heatKernel (4 * t) x + heatKernel (4 * t) y) := by
        rw [mul_add, add_comm (K * heatKernel (4 * t) x)]
        exact add_le_add (hK y) (hK x)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (show 0 ≤ K by dsimp [K]; positivity) hdθ) hsum

/-- Time derivative of the full-space heat kernel at positive times. -/
theorem hasDerivAt_heatKernel_time {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ heatKernel u.toNNReal z)
      ((z ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * heatKernel t.toNNReal z) t := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hct : 0 < c * t := mul_pos hc ht
  have hS := ((hasDerivAt_id t).const_mul c).sqrt hct.ne'
  have hI := hS.inv (Real.sqrt_pos.mpr hct).ne'
  have hD := ((hasDerivAt_id t).const_mul (2 : ℝ)).inv (show 2 * t ≠ 0 by positivity)
  have hE := (hD.const_mul (-(z ^ 2))).exp
  have h := hI.mul hE
  have hEq : (fun u : ℝ ↦ heatKernel u.toNNReal z) =ᶠ[𝓝 t]
      fun u ↦ (√(c * u))⁻¹ * Real.exp (-(z ^ 2) * (2 * u)⁻¹) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [heatKernel_apply, Real.coe_toNNReal _ hu.le, div_eq_mul_inv]
  have h' := h.congr_of_eventuallyEq hEq
  convert h' using 1
  rw [heatKernel_apply, Real.coe_toNNReal _ ht.le, div_eq_mul_inv]
  simp only [id_eq, Pi.inv_apply, mul_one]
  have hr : √(c * t) ^ 2 = c * t := Real.sq_sqrt hct.le
  have hr' : √(c * t) ≠ 0 := (Real.sqrt_pos.mpr hct).ne'
  have hconst : -(c / (2 * √(c * t))) / (√(c * t)) ^ 2 =
      -(1 / (2 * t)) * (√(c * t))⁻¹ := by
    rw [hr]
    field_simp
  dsimp only [c] at hr hr' hconst ⊢
  rw [hconst]
  field_simp
  ring

/-- The time derivative has one inverse time in addition to a Gaussian
profile with enlarged variance. -/
theorem abs_deriv_heatKernel_time_le {t : ℝ≥0} (ht : 0 < t) (z : ℝ) :
    |(z ^ 2 / (2 * (t : ℝ) ^ 2) - 1 / (2 * (t : ℝ))) * heatKernel t z| ≤
      (3 * √(2 : ℝ) / (t : ℝ)) * heatKernel (2 * t) z := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  let q := z ^ 2 / (4 * (t : ℝ))
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hqexp : q * Real.exp (-q) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show q ≤ Real.exp q by linarith [Real.add_one_le_exp q])
      (Real.exp_nonneg (-q))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hexp : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have hbound : |2 * q - 1 / 2| * Real.exp (-q) ≤ 3 := by
    have h₁ : |2 * q - 1 / 2| ≤ 2 * q + 1 / 2 := by
      simpa only [abs_of_nonneg (show 0 ≤ 2 * q by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        using abs_sub (2 * q) (1 / 2)
    refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg _)).trans ?_
    linarith only [hqexp, hexp]
  have hscale : z ^ 2 / (2 * (t : ℝ) ^ 2) - 1 / (2 * (t : ℝ)) = (2 * q - 1 / 2) / (t : ℝ) := by
    dsimp only [q]
    field_simp
    ring
  rw [hscale, abs_mul, abs_div, abs_of_nonneg ht'.le, abs_of_nonneg (heatKernel_nonneg _ _),
    heatKernel_eq_mul_heatKernel_double ht, neg_div]
  change |2*q - 1/2| / (t:ℝ) * (√(2 : ℝ) * Real.exp (-q) * heatKernel (2*t) z) ≤ _
  calc
    _ = (|2*q - 1/2| * Real.exp (-q)) * (√(2 : ℝ) / (t : ℝ) * heatKernel (2*t) z) := by ring
    _ ≤ 3 * (√(2 : ℝ) / (t : ℝ) * heatKernel (2*t) z) :=
      mul_le_mul_of_nonneg_right hbound (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
    _ = _ := by ring

private theorem heatKernel_le_mul_heatKernel_of_le_of_le_double {s t : ℝ≥0}
    (hs : 0 < s) (hst : s ≤ t) (ht₂ : t ≤ 2 * s) (z : ℝ) :
    heatKernel s z ≤ √(2 : ℝ) * heatKernel t z := by
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have ht' : 0 < (t : ℝ) := hs'.trans_le hst'
  have ht₂' : (t : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast ht₂
  have hroot : √(2 * Real.pi * (t : ℝ)) ≤ √(2 : ℝ) * √(2 * Real.pi * (s : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_le_mul_of_nonneg_left ht₂' (show 0 ≤ 2 * Real.pi by positivity)]
  have hnorm : (√(2 * Real.pi * (s : ℝ)))⁻¹ ≤ √(2 : ℝ) * (√(2 * Real.pi * (t : ℝ)))⁻¹ := by
    have h₁ : 0 < √(2 * Real.pi * (s : ℝ)) := by positivity
    have h₂ : 0 < √(2 * Real.pi * (t : ℝ)) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h₂, inv_mul_eq_div, div_le_iff₀ h₁]
    exact hroot
  have hexp : Real.exp (-z ^ 2 / (2 * (s : ℝ))) ≤ Real.exp (-z ^ 2 / (2 * (t : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hst' (by norm_num))
  simp only [heatKernel_apply]
  rw [← mul_assoc]
  exact mul_le_mul hnorm hexp (Real.exp_nonneg _) (by positivity)

/-- Temporal increments on positive time scales with any exponent in `[0,1]`. -/
theorem abs_heatKernel_time_sub_le {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (z : ℝ) :
    |heatKernel t z - heatKernel s z| ≤ 6 * (((t : ℝ) - s) / (s : ℝ)) ^ θ *
      (heatKernel (4 * s) z + heatKernel (4 * t) z) := by
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  let d := ((t : ℝ) - s) / (s : ℝ)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hst') hs'.le
  by_cases hn : d ≤ 1
  · have ht₂ : (t : ℝ) ≤ 2 * (s : ℝ) := by
      have h := (div_le_one hs').mp hn
      linarith
    let f (u : ℝ) := heatKernel u.toNNReal z
    have hderiv (u : ℝ) (hu : u ∈ Icc (s : ℝ) t) :
        ‖deriv f u‖ ≤ (6 / (s : ℝ)) * heatKernel (4 * s) z := by
      have hu₀ : 0 < u := hs'.trans_le hu.1
      have hU : 0 < u.toNNReal := Real.toNNReal_pos.mpr hu₀
      have hprofile : heatKernel (2 * u.toNNReal) z ≤ √(2 : ℝ) * heatKernel (4 * s) z := by
        apply heatKernel_le_mul_heatKernel_of_le_of_le_double (by positivity)
        · rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ hu₀.le]
          norm_num
          linarith only [hu.2, ht₂]
        · rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul,
            Real.coe_toNNReal _ hu₀.le]
          norm_num
          linarith only [hu.1]
      have h := abs_deriv_heatKernel_time_le hU z
      rw [Real.coe_toNNReal _ hu₀.le] at h
      rw [Real.norm_eq_abs, (hasDerivAt_heatKernel_time hu₀ z).deriv]
      have hcoeff : 3 * √(2 : ℝ) / u ≤ 3 * √(2 : ℝ) / (s : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hs' hu.1
      refine h.trans ((mul_le_mul hcoeff hprofile (heatKernel_nonneg _ _) (by positivity)).trans_eq ?_)
      have h₂ := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linear_combination h₂ * (3 / (s : ℝ) * heatKernel (4 * s) z)
    have hf (u : ℝ) (hu : u ∈ Icc (s : ℝ) t) : DifferentiableAt ℝ f u :=
      (hasDerivAt_heatKernel_time (hs'.trans_le hu.1) z).differentiableAt
    have h := (convex_Icc (s : ℝ) t).norm_image_sub_le_of_norm_deriv_le
      hf hderiv
      (left_mem_Icc.mpr hst') (right_mem_Icc.mpr hst')
    simp only [f, Real.toNNReal_coe, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst')] at h
    have hdθ : d ≤ d ^ θ :=
      (Real.rpow_one d).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge' hd hn hθ hθ₁)
    refine h.trans ?_
    rw [show 6 / (s : ℝ) * heatKernel (4 * s) z * ((t : ℝ) - s) =
        6 * d * heatKernel (4 * s) z by dsimp only [d]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdθ (by norm_num))
      (le_add_of_nonneg_right (heatKernel_nonneg _ _)) (heatKernel_nonneg _ _) (by positivity)
  · have hdθ : 1 ≤ d ^ θ := Real.one_le_rpow (le_of_not_ge hn) hθ
    have hk (u : ℝ≥0) (hu : 0 < u) : heatKernel u z ≤ 2 * heatKernel (4 * u) z := by
      have h := (heatKernel_le_mul_heatKernel_double hu z).trans
        (mul_le_mul_of_nonneg_left (heatKernel_le_mul_heatKernel_double (t := 2*u) (by positivity) z)
          (Real.sqrt_nonneg 2))
      rwa [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        show 2 * (2*u) = 4*u by ring] at h
    have hsq : 2 ≤ 6 * d ^ θ := by linarith
    calc
      _ ≤ heatKernel t z + heatKernel s z := by
        simpa only [abs_of_nonneg (heatKernel_nonneg _ _)] using abs_sub (heatKernel t z) (heatKernel s z)
      _ ≤ 2 * (heatKernel (4 * s) z + heatKernel (4 * t) z) := by
        rw [mul_add, add_comm (2 * heatKernel (4*s) z)]
        exact add_le_add (hk t (hs.trans_le hst)) (hk s hs)
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))

end HalfSpaceKPZ
