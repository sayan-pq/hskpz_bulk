module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoHiddenKernel
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # The hidden-coordinate concentration at the two-line entrance -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyRankTwoHiddenWeight_cosh (x y : ℝ) :
    oyRankTwoHiddenWeight x y = exp (-(exp (-x)*(2*cosh y))) := by
  unfold oyRankTwoHiddenWeight oyRankTwoHiddenRight oyRankTwoHiddenLeft
  rw [show y-x = -x+y by ring,show -y-x = -x+(-y) by ring,exp_add,exp_add,Real.cosh_eq]
  congr 1
  ring

private theorem measureReal_hiddenInterval (ε : ℝ) (hε : 0 < ε) :
    (volume : Measure ℝ).real (Icc (-(ε/2)) (ε/2)) = ε := by
  rw [measureReal_def,Real.volume_Icc]
  rw [show ε/2 - -(ε/2) = ε by ring,ENNReal.toReal_ofReal hε.le]

/-- The normalized hidden state has exponentially small tails as the
visible half-gap starts far below zero. -/
theorem oyRankTwoHiddenKernel_tail_bound (x ε : ℝ) (hx : x ≤ 0) (hε : 0 < ε) :
    (oyRankTwoHiddenKernel x).real {y | ε ≤ |y|} ≤
      oyRankTwoHiddenGroundState 0/ε *
        exp (2*cosh ε-2*(cosh ε-cosh (ε/2))*exp (-x)) := by
  let S : Set ℝ := {y | ε ≤ |y|}
  let I := Icc (-(ε/2)) (ε/2)
  let A := exp (-x)
  let b := 2*cosh ε
  let c := 2*cosh (ε/2)
  have hA : 1 ≤ A := one_le_exp (neg_nonneg.mpr hx)
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hK (x y : ℝ) : 0 ≤ oyRankTwoHiddenWeight x y := (exp_pos _).le
  have hLower (y : ℝ) (hy : y ∈ I) : exp (-(A*c)) ≤ oyRankTwoHiddenWeight x y := by
    have hy' : |y| ≤ ε/2 := abs_le.mpr hy
    have hc : cosh y ≤ cosh (ε/2) := Real.cosh_le_cosh.mpr (by
      rwa [abs_of_pos (half_pos hε)])
    rw [oyRankTwoHiddenWeight_cosh]
    apply exp_le_exp.mpr
    change -(A*c) ≤ -(A*(2*cosh y))
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by dsimp [c]; linarith) (exp_pos _).le)
  have hDen : ε*exp (-(A*c)) ≤ oyRankTwoHiddenGroundState x := by
    calc
      ε*exp (-(A*c)) = ∫ y in I, exp (-(A*c)) := by
        rw [integral_const,measureReal_def,Measure.restrict_apply_univ,← measureReal_def,
          show (volume : Measure ℝ).real I = ε from measureReal_hiddenInterval ε hε,smul_eq_mul]
      _ ≤ ∫ y in I, oyRankTwoHiddenWeight x y := by
        have hI : IntegrableOn (fun _ : ℝ ↦ exp (-(A*c))) I :=
          integrableOn_const (measure_Icc_lt_top.ne)
        exact setIntegral_mono_on hI (integrable_oyRankTwoHiddenWeight x).integrableOn measurableSet_Icc hLower
      _ ≤ oyRankTwoHiddenGroundState x := setIntegral_le_integral (integrable_oyRankTwoHiddenWeight x)
        (ae_of_all _ (hK x))
  have hUpper (y : ℝ) (hy : y ∈ S) :
      oyRankTwoHiddenWeight x y ≤ exp (-((A-1)*b))*oyRankTwoHiddenWeight 0 y := by
    have hy' : ε ≤ |y| := hy
    have hc : cosh ε ≤ cosh y := Real.cosh_le_cosh.mpr (by rwa [abs_of_pos hε])
    rw [oyRankTwoHiddenWeight_cosh,oyRankTwoHiddenWeight_cosh,neg_zero,exp_zero,one_mul,← exp_add]
    apply exp_le_exp.mpr
    change -(A*(2*cosh y)) ≤ -((A-1)*b)+ -(2*cosh y)
    have hb : (A-1)*b ≤ (A-1)*(2*cosh y) :=
      mul_le_mul_of_nonneg_left (by dsimp [b]; linarith) (sub_nonneg.mpr hA)
    linarith
  have hNum : ∫ y in S, oyRankTwoHiddenWeight x y ≤
      exp (-((A-1)*b))*oyRankTwoHiddenGroundState 0 := by
    calc
      _ ≤ ∫ y in S, exp (-((A-1)*b))*oyRankTwoHiddenWeight 0 y :=
        setIntegral_mono_on (integrable_oyRankTwoHiddenWeight x).integrableOn
          ((integrable_oyRankTwoHiddenWeight 0).const_mul _).integrableOn hS hUpper
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (integrable_oyRankTwoHiddenWeight 0) (ae_of_all _ (hK 0))) (exp_pos _).le
  change (oyRankTwoHiddenKernel x).real S ≤ _
  rw [oyRankTwoHiddenKernel_real_apply x hS]
  apply (div_le_div₀ (mul_nonneg (exp_pos _).le (oyRankTwoHiddenGroundState_pos _).le)
    hNum (mul_pos hε (exp_pos _)) hDen).trans_eq
  rw [mul_comm (exp (-((A-1)*b))),mul_div_mul_comm,← exp_sub]
  congr 2
  dsimp [A,b,c]
  ring

/-- At the entrance the hidden Brownian half-gap concentrates at zero. -/
theorem tendsto_oyRankTwoHiddenKernel_entrance_tail (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun x ↦ (oyRankTwoHiddenKernel x).real {y | ε ≤ |y|}) atBot (𝓝 0) := by
  let c := 2*(cosh ε-cosh (ε/2))
  have hc : cosh (ε/2) < cosh ε :=
    Real.cosh_strictMonoOn (half_pos hε).le hε.le (half_lt_self hε)
  have hcp : 0 < c := mul_pos (by norm_num) (sub_pos.mpr hc)
  have hA : Tendsto (fun x : ℝ ↦ c*exp (-x)) atBot atTop :=
    (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop hcp
  have hExponent : Tendsto (fun x : ℝ ↦ 2*cosh ε-c*exp (-x)) atBot atBot := by
    refine tendsto_atBot.2 fun b ↦ ?_
    filter_upwards [(tendsto_atTop.1 hA) (2*cosh ε-b)] with x hx
    linarith
  have hBound : Tendsto (fun x : ℝ ↦ (oyRankTwoHiddenGroundState 0/ε)*
      exp (2*cosh ε-c*exp (-x))) atBot (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      tendsto_const_nhds.mul (tendsto_exp_atBot.comp hExponent)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  exact oyRankTwoHiddenKernel_tail_bound x ε hx hε

end HalfSpaceKPZ.Polymer
