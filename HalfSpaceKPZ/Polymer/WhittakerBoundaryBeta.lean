module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterBoundary
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The beta factor at a two-coordinate Whittaker boundary -/

noncomputable section

public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem sigmoid_positive_coordinates (x : ℝ) :
    log (sigmoid x) = x - log (1 + exp x) ∧
      log (1 - sigmoid x) = -log (1 + exp x) := by
  have hP : 0 < 1 + exp x := by positivity
  have hEq : 1 - sigmoid x = (1 + exp x)⁻¹ := by
    rw [← sigmoid_neg, sigmoid_def, neg_neg,add_comm]
  have hQ : sigmoid x = exp x / (1 + exp x) := by
    rw [sigmoid_def,exp_neg]
    field_simp [exp_ne_zero x, hP.ne']
    ring
  exact ⟨by rw [hQ, log_div (exp_ne_zero x) hP.ne',log_exp],by rw [hEq,log_inv]⟩

private def betaLogDensity (u v : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (u*(x:ℂ)-(u+v)*(log (1+exp x):ℂ))

private theorem betaLogDensity_eq (u v : ℂ) (x : ℝ) :
    betaLogDensity u v x =
      |sigmoid x*(1-sigmoid x)| • ((sigmoid x:ℂ)^(u-1)*(1-(sigmoid x:ℂ))^(v-1)) := by
  let y := sigmoid x
  let b := 1-y
  have hy : 0 < y := sigmoid_pos _
  have hb : 0 < b := sub_pos.mpr (sigmoid_lt_one _)
  have hylog : log y = x-log (1+exp x) := (sigmoid_positive_coordinates x).1
  have hblog : log b = -log (1+exp x) := (sigmoid_positive_coordinates x).2
  have hEy : Complex.exp (log y:ℂ) = (y:ℂ) := by rw [← Complex.ofReal_exp,exp_log hy]
  have hEb : Complex.exp (log b:ℂ) = (b:ℂ) := by rw [← Complex.ofReal_exp,exp_log hb]
  show _ = |y*b| • ((y:ℂ)^(u-1)*(1-(y:ℂ))^(v-1))
  have hcast : 1-(y:ℂ) = (b:ℂ) := by push_cast [b]; rfl
  rw [abs_of_pos (mul_pos hy hb),Complex.real_smul,Complex.ofReal_mul,hcast]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hb.ne')]
  rw [← Complex.ofReal_log hy.le,← Complex.ofReal_log hb.le]
  rw [← hEy,← hEb]
  -- Keep the logarithms in the exponent before simplifying the real coordinates.
  simp only [← Complex.exp_add]
  unfold betaLogDensity
  congr 1
  rw [hylog,hblog]
  push_cast
  ring

private theorem integrable_betaLogDensity {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Integrable (betaLogDensity u v) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := (univ : Set ℝ))
    MeasurableSet.univ (fun x _ ↦ (hasDerivAt_sigmoid x).hasDerivWithinAt) sigmoid_injective.injOn
    (fun y ↦ (y:ℂ)^(u-1)*(1-(y:ℂ))^(v-1))
  rw [Set.image_univ,range_sigmoid,integrableOn_univ] at h
  simp_rw [← betaLogDensity_eq] at h
  exact h.mp ((Complex.betaIntegral_convergent hu hv).1.mono_set Ioo_subset_Ioc_self)

private theorem integral_betaLogDensity (u v : ℂ) :
    (∫ x : ℝ, betaLogDensity u v x) = Complex.betaIntegral u v := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ))
    MeasurableSet.univ (fun x _ ↦ (hasDerivAt_sigmoid x).hasDerivWithinAt) sigmoid_injective.injOn
    (fun y ↦ (y:ℂ)^(u-1)*(1-(y:ℂ))^(v-1))
  rw [Set.image_univ,range_sigmoid,Measure.restrict_univ] at h
  simp_rw [← betaLogDensity_eq] at h
  rw [← h,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

private theorem logBoundarySplit (u v z : ℂ) (s y : ℝ) :
    Complex.exp (u*((s+y:ℝ):ℂ)+v*(y:ℂ)+(z-u-v)*(log (exp (s+y)+exp y):ℂ)-
      ((exp (s+y)+exp y:ℝ):ℂ)) =
        betaLogDensity u v s * complexLogInverseGammaWeight z (-(y+log (1+exp s))) := by
  have h₁ : exp (s+y)+exp y = exp y*(1+exp s) := by rw [exp_add]; ring
  have h₂ : log (exp (s+y)+exp y) = y+log (1+exp s) := by
    rw [h₁,log_mul (exp_ne_zero y) (show 1+exp s ≠ 0 by positivity),log_exp]
  have h₃ : exp (y+log (1+exp s)) = exp y*(1+exp s) := by rw [exp_add,exp_log (by positivity)]
  rw [h₂,h₁,betaLogDensity,complexLogInverseGammaWeight,neg_neg,h₃,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A two-coordinate log integration splits into an Euler Gamma factor
for the total and a Beta factor for the fraction. -/
theorem integral_logBoundaryBetaGamma {u v z : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    (hz : 0 < z.re) :
    (∫ y : ℝ, ∫ x : ℝ, Complex.exp (u*(x:ℂ)+v*(y:ℂ)+(z-u-v)*(log (exp x+exp y):ℂ)-
      ((exp x+exp y:ℝ):ℂ))) =
      Complex.Gamma z * (Complex.Gamma u*Complex.Gamma v/Complex.Gamma (u+v)) := by
  let g := betaLogDensity u v
  let h := complexLogInverseGammaWeight z
  let L (s : ℝ) := log (1+exp s)
  let K (p : ℝ × ℝ) := g p.1 * h (-(p.2+L p.1))
  have hComp (s : ℝ) : MeasurePreserving (fun y : ℝ ↦ -(y+L s)) volume volume := by
    have hT := (Measure.measurePreserving_neg (volume : Measure ℝ)).comp
      (measurePreserving_add_right (volume : Measure ℝ) (L s))
    exact hT
  have hMeq (s : ℝ) : MeasurableEmbedding (fun y : ℝ ↦ -(y+L s)) :=
    (((Homeomorph.addRight (L s)).trans (Homeomorph.neg ℝ)).toMeasurableEquiv).measurableEmbedding
  have hI : Integrable K ((volume : Measure ℝ).prod volume) := by
    have hL : Continuous L :=
      (continuous_const.add continuous_exp).log (fun s ↦ (add_pos one_pos (exp_pos s)).ne')
    have hg : Continuous g := by
      change Continuous (fun s : ℝ ↦ Complex.exp (u*(s:ℂ)-(u+v)*(L s:ℂ)))
      fun_prop
    have hh : Continuous h := by unfold h complexLogInverseGammaWeight; fun_prop
    have hK : Continuous K := by
      unfold K
      fun_prop
    refine (integrable_prod_iff hK.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact ae_of_all _ fun s ↦ ((hComp s).integrable_comp_of_integrable
        (integrable_complexLogInverseGammaWeight hz)).const_mul (g s)
    · have hEq (s : ℝ) : (∫ y : ℝ, ‖K (s,y)‖) = ‖g s‖*(∫ y : ℝ, ‖h y‖) := by
        simp only [K,norm_mul,integral_const_mul]
        rw [(hComp s).integral_comp (hMeq s) (fun y ↦ ‖h y‖)]
      simpa only [hEq] using (integrable_betaLogDensity hu hv).norm.mul_const (∫ y : ℝ, ‖h y‖)
  have hT (y : ℝ) : (∫ x : ℝ, Complex.exp (u*(x:ℂ)+v*(y:ℂ)+(z-u-v)*(log (exp x+exp y):ℂ)-
      ((exp x+exp y:ℝ):ℂ))) = ∫ s : ℝ, K (s,y) := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure ℝ)) _ y]
    simp only [K,g,h,L,logBoundarySplit]
  simp_rw [hT]
  rw [integral_integral_swap (f := fun y s : ℝ ↦ K (s,y)) hI.swap]
  have hF (s : ℝ) : (∫ y : ℝ, K (s,y)) = g s*Complex.Gamma z := by
    simp only [K,integral_const_mul]
    rw [(hComp s).integral_comp (hMeq s) h,integral_complexLogInverseGammaWeight hz]
  simp_rw [hF,integral_mul_const,g,integral_betaLogDensity,Complex.betaIntegral_eq_Gamma_mul_div u v hu hv]
  exact mul_comm _ _

/-- After the shared Baxter input is integrated in rank two, the two
remaining terminal log coordinates give this Beta–Gamma factor. -/
theorem integral_logWhittakerRankTwoBoundary {ell b : ℂ} (hell : 0 < ell.re) (hb : 0 < b.re)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ y : ℝ, ∫ x : ℝ, Complex.exp (-(ell+(a:ℂ))*(x:ℂ)+(a:ℂ)*(y:ℂ)+
      (b+(a:ℂ))*((x-log (exp x+exp y):ℝ):ℂ)-
      ((r*exp (-x)+r*exp (-y):ℝ):ℂ))) =
      Complex.exp (-ell*(log r:ℂ))*Complex.Gamma ell*
        (Complex.Gamma (ell+(a:ℂ))*Complex.Gamma b/Complex.Gamma (ell+(a:ℂ)+b)) := by
  let c := log r
  let T (x : ℝ) := c-x
  let E := ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft c)).toMeasurableEquiv
  have hT : MeasurePreserving T volume volume := by
    simpa only [T,sub_eq_add_neg,Function.comp_def] using
      (measurePreserving_add_left (volume : Measure ℝ) c).comp (Measure.measurePreserving_neg volume)
  have hE : MeasurableEmbedding T := E.measurableEmbedding
  let f (x y : ℝ) := Complex.exp (-(ell+(a:ℂ))*(x:ℂ)+(a:ℂ)*(y:ℂ)+
    (b+(a:ℂ))*((x-log (exp x+exp y):ℝ):ℂ)-((r*exp (-x)+r*exp (-y):ℝ):ℂ))
  change (∫ y : ℝ, ∫ x : ℝ, f x y) = _
  rw [← hT.integral_comp hE (fun y ↦ ∫ x : ℝ, f x y)]
  have hx (y : ℝ) : (∫ x : ℝ, f x (T y)) = ∫ x : ℝ, f (T x) (T y) :=
    (hT.integral_comp hE (f · (T y))).symm
  have hP (x : ℝ) : r*exp (-T x) = exp x := by
    rw [show -T x = -c+x by unfold T; ring,exp_add,exp_neg,show exp c = r from exp_log hr]
    rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have hLog (x y : ℝ) : T x-log (exp (T x)+exp (T y)) = y-log (exp x+exp y) := by
    have hExp : exp (T x)+exp (T y) = exp (c-x-y)*(exp x+exp y) := by
      rw [mul_add,← exp_add,← exp_add]
      unfold T
      rw [show c-x-y+x = c-y by ring,show c-x-y+y = c-x by ring,add_comm]
    rw [hExp,log_mul (exp_ne_zero _) (add_pos (exp_pos _) (exp_pos _)).ne',log_exp]
    unfold T
    ring
  have hF (x y : ℝ) : f (T x) (T y) =
      Complex.exp (-ell*(c:ℂ)) * Complex.exp ((ell+(a:ℂ))*(x:ℂ)+b*(y:ℂ)+
        (ell-(ell+(a:ℂ))-b)*(log (exp x+exp y):ℂ)-((exp x+exp y:ℝ):ℂ)) := by
    unfold f
    rw [hLog,hP,hP,← Complex.exp_add]
    congr 1
    unfold T
    push_cast
    ring
  simp_rw [hx,hF,integral_const_mul,integral_logBoundaryBetaGamma (u := ell+(a:ℂ)) (v := b) (z := ell)
    (by rw [Complex.add_re,Complex.ofReal_re]; positivity) hb hell]
  ring

end HalfSpaceKPZ.Polymer
