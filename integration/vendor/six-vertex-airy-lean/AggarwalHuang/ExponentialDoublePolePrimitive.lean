import AggarwalHuang.VerticalContourDoublePole
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# An explicit second primitive for the exponential double pole

The removable exponential slope has one global wedge primitive.
Adding the actual logarithm on its slit plane gives E′(z)=exp(-z)/z;
the explicit function -exp(-z)-(1+z)E(z) then has second derivative
exp(-z)/z². The normalized entire remainder has a proved local bound.
-/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 700000

def exponentialLogRemainderSlope : ℂ → ℂ := dslope (fun z : ℂ => Complex.exp (-z)) 0

def exponentialLogRemainder (z : ℂ) : ℂ := Complex.wedgeIntegral 0 z exponentialLogRemainderSlope

def exponentialLogPrimitive (z : ℂ) : ℂ := Complex.log z+exponentialLogRemainder z

def exponentialDoublePolePrimitive (z : ℂ) : ℂ :=
  -Complex.exp (-z)-(1+z)*exponentialLogPrimitive z

def exponentialDoublePolePrimitiveDeriv (z : ℂ) : ℂ :=
  -exponentialLogPrimitive z-Complex.exp (-z)/z

theorem differentiable_exponentialLogRemainderSlope : Differentiable ℂ exponentialLogRemainderSlope :=
  differentiable_dslope_entire (Complex.differentiable_exp.comp differentiable_neg) 0

theorem exponentialLogRemainderSlope_of_ne {z : ℂ} (hz : z ≠ 0) :
    exponentialLogRemainderSlope z = (Complex.exp (-z)-1)/z := by
  simp only [exponentialLogRemainderSlope,dslope_of_ne _ hz,slope_def_field,neg_zero,Complex.exp_zero,sub_zero]

theorem exponentialLogRemainderSlope_zero : exponentialLogRemainderSlope 0 = -1 := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-1) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).neg.cexp
  rw [exponentialLogRemainderSlope,dslope_same,h.deriv]

theorem hasDerivAt_exponentialLogRemainder (z : ℂ) :
    HasDerivAt exponentialLogRemainder (exponentialLogRemainderSlope z) z := by
  have hD : DifferentiableOn ℂ exponentialLogRemainderSlope (ball 0 (‖z‖+1)) :=
    differentiable_exponentialLogRemainderSlope.differentiableOn
  exact hD.isConservativeOn.hasDerivAt_wedgeIntegral hD.continuousOn
    (by simp only [mem_ball,dist_zero_right]; linarith : z ∈ ball 0 (‖z‖+1))

theorem exponentialLogRemainder_zero : exponentialLogRemainder 0 = 0 := by
  simp [exponentialLogRemainder, Complex.wedgeIntegral]

theorem norm_exponentialLogRemainderSlope_le_two {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖exponentialLogRemainderSlope z‖ ≤ 2 := by
  by_cases hZero : z = 0
  · rw [hZero,exponentialLogRemainderSlope_zero]
    norm_num
  · rw [exponentialLogRemainderSlope_of_ne hZero,norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hZero)).mpr
    simpa only [norm_neg] using Complex.norm_exp_sub_one_le (by simpa only [norm_neg] using hz : ‖-z‖ ≤ 1)

theorem norm_exponentialLogRemainder_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖exponentialLogRemainder z‖ ≤ 2*‖z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w (_ : w ∈ closedBall (0:ℂ) 1) => (hasDerivAt_exponentialLogRemainder w).hasDerivWithinAt)
    (fun w hw => norm_exponentialLogRemainderSlope_le_two (by simpa only [mem_closedBall,dist_zero_right] using hw))
    (convex_closedBall (0:ℂ) (1:ℝ))
    (by simp : (0:ℂ) ∈ closedBall (0:ℂ) 1)
    (by simpa only [mem_closedBall,dist_zero_right] using hz : z ∈ closedBall (0:ℂ) 1)
  simpa only [exponentialLogRemainder_zero,sub_zero] using h

theorem hasDerivAt_exponentialLogPrimitive {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt exponentialLogPrimitive (Complex.exp (-z)/z) z := by
  have h := (Complex.hasDerivAt_log hz).add (hasDerivAt_exponentialLogRemainder z)
  convert h using 1
  · rfl
  rw [exponentialLogRemainderSlope_of_ne (Complex.slitPlane_ne_zero hz)]
  field_simp [Complex.slitPlane_ne_zero hz]
  ring

theorem hasDerivAt_exponentialDoublePolePrimitive {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt exponentialDoublePolePrimitive (exponentialDoublePolePrimitiveDeriv z) z := by
  have hExp : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-z)) z := by
    simpa using (hasDerivAt_id z).neg.cexp
  have h := hExp.neg.sub (((hasDerivAt_id z).const_add 1).mul (hasDerivAt_exponentialLogPrimitive hz))
  convert h using 1
  · rfl
  dsimp only [exponentialDoublePolePrimitiveDeriv, id_eq]
  field_simp [Complex.slitPlane_ne_zero hz]
  ring

theorem hasDerivAt_exponentialDoublePolePrimitiveDeriv {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt exponentialDoublePolePrimitiveDeriv (Complex.exp (-z)/z^2) z := by
  have hExp : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-z)) z := by
    simpa using (hasDerivAt_id z).neg.cexp
  have h := (hasDerivAt_exponentialLogPrimitive hz).neg.sub
    (hExp.div (hasDerivAt_id z) (Complex.slitPlane_ne_zero hz))
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp [Complex.slitPlane_ne_zero hz]
    ring

theorem norm_exponentialDoublePolePrimitive_le_log_norm {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖exponentialDoublePolePrimitive z‖ ≤
      Real.exp 1+2*(Real.pi+2)+2*|Real.log ‖z‖| := by
  have hExp : ‖Complex.exp (-z)‖ ≤ Real.exp 1 :=
    (Complex.norm_exp_le_exp_norm (-z)).trans (Real.exp_le_exp.mpr (by simpa using hz))
  have hLog : ‖Complex.log z‖ ≤ |Real.log ‖z‖|+Real.pi := by
    calc
      _ ≤ |(Complex.log z).re|+|(Complex.log z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        rw [Complex.log_re,Complex.log_im]
        exact add_le_add_right (Complex.abs_arg_le_pi z) _
  have hE : ‖exponentialLogPrimitive z‖ ≤ |Real.log ‖z‖|+Real.pi+2 := by
    have hS : ‖exponentialLogRemainder z‖ ≤ 2 :=
      (norm_exponentialLogRemainder_le_two_mul hz).trans (by linarith)
    exact (norm_add_le _ _).trans (add_le_add hLog hS)
  have hOne : ‖(1:ℂ)+z‖ ≤ 2 := (norm_add_le _ _).trans (by simp only [norm_one]; linarith)
  calc
    _ ≤ ‖Complex.exp (-z)‖+‖(1:ℂ)+z‖*‖exponentialLogPrimitive z‖ := by
      simpa only [exponentialDoublePolePrimitive,norm_neg,norm_mul] using
        norm_sub_le (-Complex.exp (-z)) ((1+z)*exponentialLogPrimitive z)
    _ ≤ Real.exp 1+2*(|Real.log ‖z‖|+Real.pi+2) :=
      add_le_add hExp (mul_le_mul hOne hE (norm_nonneg _) (by norm_num))
    _ = _ := by ring

theorem pos_real_mul_mem_slitPlane {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (δ:ℂ)*z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  exact hz.elim (fun h => Or.inl (mul_pos hδ h))
    (fun h => Or.inr (mul_ne_zero hδ.ne' h))

def scaledExponentialDoublePolePrimitive (δ : ℝ) (z : ℂ) : ℂ :=
  exponentialDoublePolePrimitive ((δ:ℂ)*z)

def scaledExponentialDoublePolePrimitiveDeriv (δ : ℝ) (z : ℂ) : ℂ :=
  (δ:ℂ)*exponentialDoublePolePrimitiveDeriv ((δ:ℂ)*z)

theorem hasDerivAt_scaledExponentialDoublePolePrimitive {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (scaledExponentialDoublePolePrimitive δ)
      (scaledExponentialDoublePolePrimitiveDeriv δ z) z := by
  have h := (hasDerivAt_exponentialDoublePolePrimitive (pos_real_mul_mem_slitPlane hδ hz)).comp z
    ((hasDerivAt_id z).const_mul (δ:ℂ))
  unfold scaledExponentialDoublePolePrimitive scaledExponentialDoublePolePrimitiveDeriv
  simpa only [Function.comp_def, mul_one, mul_comm] using h

theorem hasDerivAt_scaledExponentialDoublePolePrimitiveDeriv {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (scaledExponentialDoublePolePrimitiveDeriv δ)
      (Complex.exp (-(δ:ℂ)*z)/z^2) z := by
  have h := ((hasDerivAt_exponentialDoublePolePrimitiveDeriv (pos_real_mul_mem_slitPlane hδ hz)).comp z
    ((hasDerivAt_id z).const_mul (δ:ℂ))).const_mul (δ:ℂ)
  convert h using 1
  · rfl
  · rw [mul_one]
    have hd : (δ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp [hd,Complex.slitPlane_ne_zero hz]

end
end AggarwalHuang
