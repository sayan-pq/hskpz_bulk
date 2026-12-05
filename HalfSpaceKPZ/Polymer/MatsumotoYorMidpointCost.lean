module

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Midpoint Gaussian cost and its telescoping approximation -/

noncomputable section
public section

open Real

namespace HalfSpaceKPZ.Polymer

private theorem two_sinh_bounded (x : ℝ) (hx : |x| ≤ 1) :
    |2*sinh x| ≤ 4*|x| := by
  have h := abs_exp_sub_one_le hx
  have hn := abs_exp_sub_one_le (x := -x) (by rwa [abs_neg])
  rw [abs_neg] at hn
  rw [sinh_eq,show 2*((exp x-exp (-x))/2) =
    (exp x-1)-(exp (-x)-1) by ring]
  linarith only [abs_sub (exp x-1) (exp (-x)-1),h,hn]

private theorem two_sinh_sub_linear_bounded (x : ℝ) (hx : |x| ≤ 1) :
    |2*sinh x-2*x| ≤ |x|^3 := by
  have h := Real.exp_bound (n := 3) hx (by decide)
  have hn := Real.exp_bound (x := -x) (n := 3) (by rwa [abs_neg]) (by decide)
  norm_num [Finset.sum_range_succ] at h hn
  rw [sinh_eq,show 2*((exp x-exp (-x))/2)-2*x =
    (exp x-(1+x+x^2/2))-(exp (-x)-(1+-x+(-x)^2/2)) by ring]
  rw [neg_sq]
  refine (abs_sub _ _).trans ((add_le_add h hn).trans ?_)
  have hCube : 0 ≤ |x|^3 := by positivity
  linarith only [hCube]

/-- The midpoint inverse Brownian cost has an exact hyperbolic telescoping
form before using the cubic remainder of the hyperbolic sine. -/
theorem matsumotoYorMidpointCost_sinh {c δ H H' x y : ℝ}
    (hH : 0 < H) (hH' : 0 < H') (h : H' = H-c*δ*exp (x+y)) :
    let b := log (H/H')
    δ*(c*exp (2*y)/H' - c*exp (2*x)/H) =
      (2*sinh (b/2))*(2*sinh (y-x+b/2)) := by
  dsimp
  let b := log (H/H')
  have hb : exp b = H/H' := exp_log (div_pos hH hH')
  have hbp : exp b * H' = H := by rw [hb,div_mul_cancel₀ _ hH'.ne']
  have hbm : exp (-b) * H = H' := by
    rw [exp_neg,hb,inv_div,div_mul_cancel₀ _ hH.ne']
  have hδ : c*δ = (H-H') / exp (x+y) := by
    apply (eq_div_iff (exp_pos _).ne').mpr
    linarith only [h]
  have h₁ : exp (2*y)/exp (x+y) = exp (y-x) := by
    rw [←exp_sub]
    congr 1
    ring
  have h₂ : exp (2*x)/exp (x+y) = exp (x-y) := by
    rw [←exp_sub]
    congr 1
    ring
  change _ = (2*sinh (b/2))*(2*sinh (y-x+b/2))
  calc
    δ*(c*exp (2*y)/H' - c*exp (2*x)/H) =
        (c*δ)*(exp (2*y)/H'-exp (2*x)/H) := by ring
    _ = (H-H')*(exp (y-x)/H'-exp (x-y)/H) := by
      rw [hδ,←h₁,←h₂]
      ring
    _ = (1-exp (-b))*(exp (y-x+b)-exp (x-y)) := by
      rw [exp_add, hb,exp_neg,hb,inv_div]
      field_simp
    _ = (2*sinh (b/2))*(2*sinh (y-x+b/2)) := by
      rw [sinh_eq,sinh_eq]
      have hform :
          (1-exp (-b))*(exp (y-x+b)-exp (x-y)) =
            exp (y-x+b)-exp (x-y)-exp (y-x)+exp (x-y-b) := by
        calc
          _ = exp (y-x+b)-exp (x-y)-exp (-b)*exp (y-x+b)+exp (-b)*exp (x-y) := by ring
          _ = _ := by
            rw [show exp (-b)*exp (y-x+b) = exp (y-x) by rw [←exp_add]; congr 1; ring,
              show exp (-b)*exp (x-y) = exp (x-y-b) by rw [←exp_add]; congr 1; ring]
      rw [hform]
      have hab : exp (b/2)*exp (y-x+b/2) = exp (y-x+b) := by rw [←exp_add]; congr 1; ring
      have hac : exp (b/2)*exp (-(y-x+b/2)) = exp (x-y) := by rw [←exp_add]; congr 1; ring
      have hdb : exp (-(b/2))*exp (y-x+b/2) = exp (y-x) := by rw [←exp_add]; congr 1; ring
      have hdc : exp (-(b/2))*exp (-(y-x+b/2)) = exp (x-y-b) := by rw [←exp_add]; congr 1; ring
      rw [←hab,←hac,←hdb,←hdc]
      ring

/-- Cubic error where the midpoint Gaussian cost is decomposed into a
telescoping contribution and two small hyperbolic remainders. -/
theorem abs_matsumotoYorMidpointCost_error {b z : ℝ} (hb : |b| ≤ 1) (hz : |z| ≤ 1) :
    |(2*sinh b)*(2*sinh z)-4*b*z| ≤ 4 * |b|^3 * |z| + 2 * |b| * |z|^3 := by
  calc
    |(2*sinh b)*(2*sinh z)-4*b*z| =
        |(2*sinh b-2*b)*(2*sinh z)+(2*b)*(2*sinh z-2*z)| := by congr 1; ring
    _ ≤ |(2*sinh b-2*b)*(2*sinh z)|+|(2*b)*(2*sinh z-2*z)| := abs_add_le _ _
    _ ≤ 4 * |b|^3 * |z| + 2 * |b| * |z|^3 := by
      rw [abs_mul (2*sinh b-2*b) (2*sinh z), abs_mul (2*b) (2*sinh z-2*z),
        abs_mul (2:ℝ) b, abs_of_pos (two_pos : 0 < (2:ℝ))]
      calc
        _ ≤ |b|^3 * (4 * |z|) + (2 * |b|) * |z|^3 :=
          add_le_add (mul_le_mul (two_sinh_sub_linear_bounded b hb) (two_sinh_bounded z hz)
            (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left
              (two_sinh_sub_linear_bounded z hz) (by positivity))
        _ = _ := by ring

/-- The logarithmic increment of the inverse denominator is at most
the interval length times the exponential coefficient divided by its
positive lower bound. -/
theorem abs_log_matsumotoYorMidpoint_ratio_le {c δ h H H' x y M : ℝ}
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hh : 0 < h) (hH' : h ≤ H')
    (hx : x ≤ M) (hy : y ≤ M) (hStep : H' = H-c*δ*exp (x+y)) :
    |log (H/H')| ≤ (c*exp (2*M)/h)*δ := by
  have hPos' := hh.trans_le hH'
  have hInc : 0 ≤ c*δ*exp (x+y) := by positivity
  have hMon : H' ≤ H := by linarith only [hInc,hStep]
  have hPos := hPos'.trans_le hMon
  have hOne := (one_le_div hPos').mpr hMon
  have hLog := log_nonneg hOne
  rw [abs_of_nonneg hLog]
  calc
    log (H/H') ≤ H/H'-1 := log_le_sub_one_of_pos (div_pos hPos hPos')
    _ = c*δ*exp (x+y)/H' := by
      have hNum : H-H' = c*δ*exp (x+y) := by linarith only [hStep]
      rw [←hNum,sub_div,div_self hPos'.ne']
    _ ≤ c*δ*exp (2*M)/H' := by
      gcongr
      linarith only [hx,hy]
    _ ≤ c*δ*exp (2*M)/h := div_le_div_of_nonneg_left (by positivity) hh hH'
    _ = _ := by ring

/-- Uniform control of the logarithmic increment for either direction
of the midpoint shift. -/
theorem abs_log_matsumotoYorMidpoint_ratio_le_abs {c δ h H H' x y M : ℝ}
    (hδ : 0 ≤ δ) (hh : 0 < h) (hH : h ≤ H) (hH' : h ≤ H')
    (hx : x ≤ M) (hy : y ≤ M) (hStep : H' = H-c*δ*exp (x+y)) :
    |log (H/H')| ≤ (|c| * exp (2*M)/h)*δ := by
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc]
    exact abs_log_matsumotoYorMidpoint_ratio_le hc hδ hh hH' hx hy hStep
  · have hc' : 0 ≤ -c := neg_nonneg.mpr (le_of_not_ge hc)
    have hStep' : H = H'-(-c)*δ*exp (y+x) := by rw [add_comm y x]; linarith only [hStep]
    have hEq : log (H/H') = -(log (H'/H)) := by
      rw [log_div (hh.trans_le hH).ne' (hh.trans_le hH').ne',
        log_div (hh.trans_le hH').ne' (hh.trans_le hH).ne',neg_sub]
    rw [hEq,abs_neg,abs_of_nonpos (le_of_not_ge hc)]
    exact abs_log_matsumotoYorMidpoint_ratio_le hc' hδ hh hH hy hx hStep'

/-- Exact per-step bound for the ordinary Gaussian cost after subtracting
the telescoping term. The overall step is positive, so its reciprocal
only multiplies the cubic remainders. -/
theorem abs_matsumotoYorMidpointCost_sub_telescope {c δ H H' x y : ℝ}
    (hδ : 0 < δ) (hH : 0 < H) (hH' : 0 < H') (h : H' = H-c*δ*exp (x+y)) :
    let b := log (H/H')
    let z := y-x+b/2
    |b/2| ≤ 1 → |z| ≤ 1 →
    |(((y-x+b)^2-(y-x)^2)/δ)-(c*exp (2*y)/H' - c*exp (2*x)/H)| ≤
      (4 * |b/2|^3 * |z| + 2 * |b/2| * |z|^3)/δ := by
  intro b z hb hz
  have hEq := matsumotoYorMidpointCost_sinh hH hH' h
  change δ*(c*exp (2*y)/H'-c*exp (2*x)/H) = (2*sinh (b/2))*(2*sinh z) at hEq
  have hSq : (y-x+b)^2-(y-x)^2 = 4*(b/2)*z := by unfold z; ring
  have hT : c*exp (2*y)/H'-c*exp (2*x)/H = ((2*sinh (b/2))*(2*sinh z))/δ :=
    (eq_div_iff hδ.ne').mpr (by rwa [mul_comm])
  rw [hSq,hT,←sub_div,abs_div,abs_of_pos hδ,abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_matsumotoYorMidpointCost_error hb hz) hδ.le

end HalfSpaceKPZ.Polymer
