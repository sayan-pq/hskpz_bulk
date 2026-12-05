module

public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckBridge

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The regularized OU bridge clock and centered edge mean -/

noncomputable section

public section

open Filter Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The exponential divided difference with its value at zero filled in. -/
@[expose] def ouEdgeExpSlope : ℝ → ℝ := dslope exp 0

theorem continuous_ouEdgeExpSlope : Continuous ouEdgeExpSlope := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact continuousAt_dslope_same.mpr (differentiable_exp 0)
  · exact (continuousAt_dslope_of_ne hz).mpr continuous_exp.continuousAt

theorem ouEdgeExpSlope_zero : ouEdgeExpSlope 0 = 1 := by
  rw [ouEdgeExpSlope,dslope_same,Real.deriv_exp,exp_zero]

theorem ouEdgeExpSlope_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    ouEdgeExpSlope z = (exp z-1)/z := by
  rw [ouEdgeExpSlope,dslope_of_ne exp hz,slope_def_field,exp_zero,sub_zero]

theorem ouEdgeExpSlope_pos (z : ℝ) : 0 < ouEdgeExpSlope z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [ouEdgeExpSlope_of_ne_zero hz.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr hz)) hz
  · rw [ouEdgeExpSlope_zero]
    exact zero_lt_one
  · rw [ouEdgeExpSlope_of_ne_zero hz.ne']
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr hz)) hz

theorem exp_sub_one_eq_mul_ouEdgeExpSlope (z : ℝ) : exp z-1 = z*ouEdgeExpSlope z := by
  by_cases hz : z = 0
  · simp [hz,exp_zero]
  · rw [ouEdgeExpSlope_of_ne_zero hz,mul_div_cancel₀ _ hz]

/-- Brownian time in a short OU bridge as a fraction of its terminal clock. -/
@[expose] def ouEdgeClockFraction (D b u : ℝ) : ℝ :=
  (u/D)*(ouEdgeExpSlope (2*b*u)/ouEdgeExpSlope (2*b*D))

theorem ouEdgeClockFraction_zero (D u : ℝ) : ouEdgeClockFraction D 0 u = u/D := by
  simp [ouEdgeClockFraction,ouEdgeExpSlope_zero]

theorem ouEdgeClockFraction_eq {D b u : ℝ} (hD : 0 < D) (hb : 0 < b) :
    ouEdgeClockFraction D b u = ouBrownianClockReal (b*u)/ouBrownianClockReal (b*D) := by
  rw [ouEdgeClockFraction,ouBrownianClockReal,ouBrownianClockReal,
    exp_sub_one_eq_mul_ouEdgeExpSlope,exp_sub_one_eq_mul_ouEdgeExpSlope]
  rw [show (2:ℝ)*(b*u)=2*b*u by ring,show (2:ℝ)*(b*D)=2*b*D by ring]
  have hL := (ouEdgeExpSlope_pos (2*b*D)).ne'
  field_simp [hb.ne',hD.ne',hL]

theorem continuous_ouEdgeClockFraction (D : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ouEdgeClockFraction D p.1 p.2) := by
  unfold ouEdgeClockFraction
  refine (continuous_snd.div_const D).mul ((continuous_ouEdgeExpSlope.comp ?_).div
    (continuous_ouEdgeExpSlope.comp ?_) (fun p ↦ (ouEdgeExpSlope_pos _).ne')) <;> fun_prop

/-- The scaled OU mean after centering and subtracting the parabola at
physical time `a+u`. The scale parameter `b` is the square of the spatial mesh. -/
@[expose] def ouEdgeParabolicBridgeMean (a D b x y u : ℝ) : ℝ :=
  let q := ouEdgeClockFraction D b u
  exp (-(b*u))*((1-q)*x+exp (b*D)*q*y) -
    2*u*(D-u)*ouEdgeExpSlope (b*u)*ouEdgeExpSlope (b*(D-u))/(exp (b*D)+1) - (a+u)^2

theorem ouEdgeParabolicBridgeMean_zero (a D x y u : ℝ) (hD : 0 < D) :
    ouEdgeParabolicBridgeMean a D 0 x y u =
      (1-u/D)*(x-a^2)+(u/D)*(y-(a+D)^2) := by
  simp only [ouEdgeParabolicBridgeMean,ouEdgeClockFraction_zero,zero_mul,neg_zero,exp_zero,
    ouEdgeExpSlope_zero,one_mul,mul_one]
  field_simp [hD.ne']
  ring

theorem continuous_ouEdgeParabolicBridgeMean (a D : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ ouEdgeParabolicBridgeMean a D p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hClock : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ ouEdgeClockFraction D p.1 p.2.2.2) :=
    (continuous_ouEdgeClockFraction D).comp
      (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.1,p.2.2.2)))
  have hExp (z : ℝ) : exp (z*D)+1 ≠ 0 := (add_pos (exp_pos _) zero_lt_one).ne'
  unfold ouEdgeParabolicBridgeMean
  dsimp only
  refine ((?_ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ exp (- (p.1*p.2.2.2)) *
      ((1-ouEdgeClockFraction D p.1 p.2.2.2)*p.2.1+exp (p.1*D)*ouEdgeClockFraction D p.1 p.2.2.2*p.2.2.1))).sub
    (?_ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
      2*p.2.2.2*(D-p.2.2.2)*ouEdgeExpSlope (p.1*p.2.2.2)*
        ouEdgeExpSlope (p.1*(D-p.2.2.2))/(exp (p.1*D)+1)))).sub (by fun_prop)
  · fun_prop
  · have hn : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
        2*p.2.2.2*(D-p.2.2.2)*ouEdgeExpSlope (p.1*p.2.2.2)*
          ouEdgeExpSlope (p.1*(D-p.2.2.2))) := by
      have h₁ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ ouEdgeExpSlope (p.1*p.2.2.2)) :=
        continuous_ouEdgeExpSlope.comp (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1*p.2.2.2))
      have h₂ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ ouEdgeExpSlope (p.1*(D-p.2.2.2))) :=
        continuous_ouEdgeExpSlope.comp
          (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1*(D-p.2.2.2)))
      fun_prop
    have hd : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ exp (p.1*D)+1) := by fun_prop
    exact hn.div hd (fun p ↦ hExp p.1)

private theorem ouEdgeExp_center_shift (T t : ℝ) (hT : 0 < T) :
    exp (-t)*(1+(exp T-1)*((exp (2*t)-1)/(exp (2*T)-1)))-1 =
      -((exp t-1)*(exp (T-t)-1)/(exp T+1)) := by
  have hh (s : ℝ) : exp (2*s) = (exp s)^2 := by
    rw [pow_two,← exp_add]
    congr 1
    ring
  have hh' : exp (T-t) = exp T/exp t := exp_sub _ _
  have hE : exp T-1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr hT)).ne'
  have hE' : exp T+1 ≠ 0 := (add_pos (exp_pos _) zero_lt_one).ne'
  rw [exp_neg,hh,hh,hh']
  rw [show exp T^2-1 = (exp T-1)*(exp T+1) by ring]
  field_simp [hE,hE',exp_ne_zero]
  ring

/-- Exact equality between the regularized drift and the physical OU mean
after applying the edge affine rescaling and the parabolic correction. -/
theorem ouEdgeParabolicBridgeMean_eq {a D b c x y u : ℝ} (hD : 0 < D) (hb : 0 < b) (hc : 0 < c) :
    let m := 2*c/b^2
    let q := ouEdgeClockFraction D b u
    ouEdgeParabolicBridgeMean a D b x y u =
      (exp (-(b*u))*((1-q)*(m+c*x)+exp (b*D)*q*(m+c*y))-m)/c-(a+u)^2 := by
  dsimp only
  let q := ouEdgeClockFraction D b u
  let m := 2*c/b^2
  have hShift : exp (-(b*u))*(1+(exp (b*D)-1)*q)-1 =
      -((b*u*ouEdgeExpSlope (b*u))*(b*(D-u)*ouEdgeExpSlope (b*(D-u)))/(exp (b*D)+1)) := by
    unfold q
    rw [ouEdgeClockFraction_eq hD hb,ouBrownianClockReal,ouBrownianClockReal]
    have h := ouEdgeExp_center_shift (b*D) (b*u) (mul_pos hb hD)
    rw [show b*D-b*u = b*(D-u) by ring,
      exp_sub_one_eq_mul_ouEdgeExpSlope (b*u),exp_sub_one_eq_mul_ouEdgeExpSlope (b*(D-u))] at h
    simpa only [mul_assoc] using h
  change _ = (exp (-(b*u))*((1-q)*(m+c*x)+exp (b*D)*q*(m+c*y))-m)/c-(a+u)^2
  have hSplit : (exp (-(b*u))*((1-q)*(m+c*x)+exp (b*D)*q*(m+c*y))-m)/c =
      exp (-(b*u))*((1-q)*x+exp (b*D)*q*y)+(m/c)*(exp (-(b*u))*(1+(exp (b*D)-1)*q)-1) := by
    field_simp [hc.ne']
    ring
  rw [hSplit,hShift]
  unfold ouEdgeParabolicBridgeMean
  change _ - _ - _ = _
  unfold m q
  have hExp : exp (b*D)+1 ≠ 0 := (add_pos (exp_pos _) zero_lt_one).ne'
  field_simp [hb.ne',hc.ne',hExp]
  ring

end HalfSpaceKPZ.Polymer
