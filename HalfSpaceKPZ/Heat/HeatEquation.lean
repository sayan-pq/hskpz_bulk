module

public import HalfSpaceKPZ.Heat.RobinDerivativeWindow
public import HalfSpaceKPZ.Heat.DerivativeBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The differential heat equation for the deterministic kernels -/

noncomputable section

public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace HalfSpaceKPZ

/-- The second spatial derivative of the Gaussian heat kernel. -/
theorem hasDerivAt_deriv_heatKernel (t : ℝ≥0) (ht : t ≠ 0) (x : ℝ) :
    HasDerivAt (deriv (heatKernel t))
      ((x^2/(t:ℝ)^2 - 1/(t:ℝ))*heatKernel t x) x := by
  have h : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  have hf : deriv (heatKernel t) = fun x ↦ -(x/(t:ℝ))*heatKernel t x :=
    funext fun x ↦ (hasDerivAt_heatKernel t x).deriv
  rw [hf]
  have hD : HasDerivAt (fun z : ℝ ↦ -(z/(t:ℝ))) (-(1/(t:ℝ))) x := by
    exact (((hasDerivAt_id x).div_const (t:ℝ)).neg)
  convert hD.mul (hasDerivAt_heatKernel t x) using 1
  field_simp
  ring

/-- The full-line Gaussian kernel solves the heat equation with diffusion
coefficient one half. -/
theorem hasDerivAt_heatKernel_heatEquation {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ heatKernel s.toNNReal x)
      ((1/2:ℝ)*deriv (deriv (heatKernel t.toNNReal)) x) t := by
  rw [(hasDerivAt_deriv_heatKernel _ (Real.toNNReal_pos.mpr ht).ne' x).deriv,
    Real.coe_toNNReal _ ht.le]
  convert hasDerivAt_heatKernel_time ht x using 1
  ring

/-- The Dirichlet image formula solves the differential heat equation in
the terminal position. -/
theorem hasDerivAt_dirichletHeatKernel_heatEquation {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s ↦ heatKernel s.toNNReal (y-x)-heatKernel s.toNNReal (y+x))
      ((1/2:ℝ)*deriv (deriv (fun z ↦ heatKernel t.toNNReal (z-x)-
        heatKernel t.toNNReal (z+x))) y) t := by
  let N := heatKernel t.toNNReal
  have h₁ : deriv (fun z ↦ N (z-x)-N (z+x)) =
      fun z ↦ deriv N (z-x)-deriv N (z+x) := by
    funext z
    have hl := (hasDerivAt_heatKernel t.toNNReal (z-x)).comp z ((hasDerivAt_id z).sub_const x)
    have hr := (hasDerivAt_heatKernel t.toNNReal (z+x)).comp z ((hasDerivAt_id z).add_const x)
    simpa only [N, Pi.sub_def, Function.comp_def, id_eq, mul_one, (hasDerivAt_heatKernel t.toNNReal (z-x)).deriv,
      (hasDerivAt_heatKernel t.toNNReal (z+x)).deriv] using (hl.sub hr).deriv
  have h₂ (z : ℝ) := hasDerivAt_deriv_heatKernel t.toNNReal (Real.toNNReal_pos.mpr ht).ne' z
  have hLeft := (h₂ (y-x)).comp y ((hasDerivAt_id y).sub_const x)
  have hRight := (h₂ (y+x)).comp y ((hasDerivAt_id y).add_const x)
  have hY : deriv (fun z ↦ deriv N (z-x)-deriv N (z+x)) y =
      deriv (deriv N) (y-x)-deriv (deriv N) (y+x) := by
    simpa only [N, Pi.sub_def, Function.comp_def, id_eq, mul_one,(h₂ (y-x)).deriv,(h₂ (y+x)).deriv] using
      (hLeft.sub hRight).deriv
  change HasDerivAt (fun s ↦ heatKernel s.toNNReal (y-x)-heatKernel s.toNNReal (y+x))
    ((1/2:ℝ)*deriv (deriv (fun z ↦ N (z-x)-N (z+x))) y) t
  rw [h₁,hY,mul_sub]
  exact (hasDerivAt_heatKernel_heatEquation ht (y-x)).sub (hasDerivAt_heatKernel_heatEquation ht (y+x))

private theorem heatKernel_exp_tilt {t : ℝ≥0} (ht : 0 < t) (a z : ℝ) :
    Real.exp (-a*z)*heatKernel t z = Real.exp (a^2*(t:ℝ)/2) *
      ((√(t:ℝ))⁻¹ * heatKernel 1 ((z+a*(t:ℝ))/√(t:ℝ))) := by
  have ht' : 0 < (t:ℝ) := NNReal.coe_pos.mpr ht
  have hs : √(t:ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
  have hq : -a*z + -z^2/(2*(t:ℝ)) = a^2*(t:ℝ)/2 - ((z+a*(t:ℝ))/√(t:ℝ))^2/2 := by
    rw [div_pow,Real.sq_sqrt ht'.le]
    field_simp
    ring
  simp only [heatKernel_apply,NNReal.coe_one,mul_one,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),mul_inv]
  calc
    _ = (√(2*Real.pi))⁻¹*(√(t:ℝ))⁻¹ * Real.exp (-a*z + -z^2/(2*(t:ℝ))) := by
      rw [Real.exp_add]
      ring
    _ = _ := by
      rw [hq,sub_eq_add_neg,Real.exp_add,neg_div]
      ring

private theorem robinCorrection_eq_stdGaussianTail {t : ℝ≥0} (ht : 0 < t) (a z : ℝ) :
    robinCorrection a t z = Real.exp (a*z+a^2*(t:ℝ)/2) *
      ∫ u in Ioi ((z+a*(t:ℝ))/√(t:ℝ)), heatKernel 1 u := by
  let c := (√(t:ℝ))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht))
  rw [robinCorrection_eq_integral_Ioi]
  simp_rw [heatKernel_exp_tilt ht,integral_const_mul,← integral_Ioi_translate _ z]
  have htranslate : (∫ w in Ioi (0:ℝ), heatKernel 1 ((z+w+a*(t:ℝ))/√(t:ℝ))) =
      ∫ u in Ioi (z+a*(t:ℝ)), heatKernel 1 (c*u) := by
    rw [← integral_Ioi_translate (fun u ↦ heatKernel 1 (c*u)) (z+a*(t:ℝ))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w _
    apply congrArg (heatKernel 1)
    dsimp only [c]
    ring
  have harg : c*(z+a*(t:ℝ)) = (z+a*(t:ℝ))/√(t:ℝ) := by
    dsimp only [c]
    ring
  rw [htranslate,integral_comp_mul_left_Ioi _ _ hc,smul_eq_mul,harg,Real.exp_add]
  rw [← mul_assoc c c⁻¹,mul_inv_cancel₀ hc.ne',one_mul]
  ring

/-- The positive-time derivative of the Robin image correction. -/
theorem hasDerivAt_robinCorrection_time (a z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ robinCorrection a u.toNNReal z)
      ((a^2*robinCorrection a t.toNNReal z - (a-z/t)*heatKernel t.toNNReal z)/2) t := by
  let r (u : ℝ) := (z+a*u)/√u
  let e (u : ℝ) := Real.exp (a*z+a^2*u/2)
  let tail (y : ℝ) := ∫ v in Ioi y, heatKernel 1 v
  have hs : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hr : HasDerivAt r ((a-z/t)/(2*√t)) t := by
    have h := (((hasDerivAt_id t).const_mul a).const_add z).div
      ((hasDerivAt_id t).sqrt ht.ne') hs
    convert h using 1
    · rfl
    · simp only [id_eq,mul_one,Real.sq_sqrt ht.le]
      field_simp
      rw [Real.sq_sqrt ht.le]
      ring
  have he : HasDerivAt e (a^2/2*e t) t := by
    simpa [e,mul_comm (a^2/2)] using
      ((((hasDerivAt_id t).const_mul (a^2)).div_const 2).const_add (a*z)).exp
  have hp : Integrable (heatKernel 1) := integrable_heatKernel _
  have htail := hasDerivAt_integral_Ioi (continuous_heatKernel 1) hp (r t)
  have hd := he.mul (htail.comp t hr)
  have hR : (fun u ↦ e u * tail (r u)) =ᶠ[𝓝 t] (fun u ↦ robinCorrection a u.toNNReal z) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [robinCorrection_eq_stdGaussianTail (Real.toNNReal_pos.mpr hu),Real.coe_toNNReal _ hu.le]
  have hDensity : e t * heatKernel 1 (r t) = √t * heatKernel t.toNNReal z := by
    have h := heatKernel_exp_tilt (Real.toNNReal_pos.mpr ht) a z
    rw [Real.coe_toNNReal _ ht.le] at h
    dsimp only [r,e]
    rw [Real.exp_add]
    have he' : Real.exp (a*z)*Real.exp (-a*z) = 1 := by
      rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]
    calc
      _ = Real.exp (a*z)*√t*(Real.exp (a^2*t/2)*((√t)⁻¹*heatKernel 1 ((z+a*t)/√t))) := by
        field_simp
      _ = √t * (Real.exp (a*z)*Real.exp (-a*z))*heatKernel t.toNNReal z := by
        rw [← h]
        ring
      _ = _ := by rw [he',mul_one]
  have hEq : e t * tail (r t) = robinCorrection a t.toNNReal z := hR.eq_of_nhds
  have hCalc : (a^2/2*e t)*tail (r t) + e t*(-heatKernel 1 (r t)*((a-z/t)/(2*√t))) =
      (a^2*robinCorrection a t.toNNReal z - (a-z/t)*heatKernel t.toNNReal z)/2 := by
    calc
      _ = a^2/2*(e t*tail (r t)) - ((a-z/t)/(2*√t))*(e t*heatKernel 1 (r t)) := by ring
      _ = _ := by rw [hEq,hDensity]; field_simp
  rw [← hCalc]
  exact hd.congr_of_eventuallyEq hR.symm

/-- The Robin image formula solves the differential heat equation in the
terminal position, including the one-sided boundary of its physical domain. -/
theorem hasDerivAt_robinHeatKernel_heatEquation (α : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ≥0) (y : ℝ) :
    HasDerivAt (fun u ↦ robinHeatKernelAtReal α u.toNNReal x y)
      ((1/2:ℝ)*deriv (deriv (robinHeatKernelAtReal α t.toNNReal x)) y) t := by
  let a := α-1/2
  let p := heatKernel t.toNNReal
  let R := robinCorrection a t.toNNReal
  have hT := (Real.toNNReal_pos.mpr ht).ne'
  have h₁ : deriv (robinHeatKernelAtReal α t.toNNReal x) = fun w ↦
      deriv p (w-x)+deriv p (w+x)-2*a*(a*R (x+w)-p (x+w)) := by
    funext w
    rw [(hasDerivAt_robinHeatKernelAtReal α hT x w).deriv,
      (hasDerivAt_heatKernel t.toNNReal (w-x)).deriv,(hasDerivAt_heatKernel t.toNNReal (w+x)).deriv]
    dsimp only [a,p,R]
    ring
  have hShift (f : ℝ → ℝ) (d v : ℝ) (hf : HasDerivAt f v (y+d)) :
      HasDerivAt (fun w ↦ f (w+d)) v y := by
    simpa only [Function.comp_def,id_eq,mul_one] using hf.comp y ((hasDerivAt_id y).add_const d)
  have hp (z : ℝ) := (hasDerivAt_deriv_heatKernel _ hT z)
  have hL := hShift (deriv p) (-(x:ℝ)) _ (by simpa only [sub_eq_add_neg] using hp (y-x))
  have hRt := hShift (deriv p) (x:ℝ) _ (hp (y+x))
  have hC := hShift R (x:ℝ) _ (by simpa only [add_comm y (x:ℝ)] using hasDerivAt_robinCorrection a hT (x+y))
  have hP := hShift p (x:ℝ) _ (hasDerivAt_heatKernel t.toNNReal (y+x))
  have hY := (hL.add hRt).sub ((hC.const_mul a).sub hP |>.const_mul (2*a))
  simp only [← sub_eq_add_neg, add_comm _ (x:ℝ)] at hY
  change HasDerivAt (fun w ↦ deriv p (w-x)+deriv p (x+w)-2*a*(a*R (x+w)-p (x+w))) _ y at hY
  rw [h₁]
  simp only [add_comm _ (x:ℝ)]
  rw [hY.deriv]
  have hD := ((hasDerivAt_heatKernel_time ht (y-x)).add (hasDerivAt_heatKernel_time ht (y+x))).sub
    ((hasDerivAt_robinCorrection_time a ((x:ℝ)+y) ht).const_mul (2*a))
  have hD' : HasDerivAt (fun u ↦ robinHeatKernelAtReal α u.toNNReal x y) _ t := hD
  convert hD' using 1
  simp only [Real.coe_toNNReal _ ht.le, add_comm (x:ℝ) y]
  ring

end HalfSpaceKPZ
