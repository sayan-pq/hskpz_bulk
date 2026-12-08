import AggarwalHuang.StieltjesKernelStability
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Derivatives of a finite measure's Stieltjes transform
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def stieltjesPowerIntegrand (k : ℕ) (w : ℂ) (x : ℝ) : ℂ := (((x:ℂ)-w)⁻¹)^k

def stieltjesPowerIntegral (μ : Measure ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  ∫ x, stieltjesPowerIntegrand k w x ∂μ

def stieltjesTransform (μ : Measure ℝ) : ℂ → ℂ := stieltjesPowerIntegral μ 1

private theorem norm_stieltjesPowerIntegrand_le (k : ℕ) {w : ℂ} {b : ℝ}
    (hb : 0 < b) (hW : b ≤ w.im) (x : ℝ) :
    ‖stieltjesPowerIntegrand k w x‖ ≤ b⁻¹^k := by
  have h : w.im ≤ ‖(x:ℂ)-w‖ := by
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos (hb.trans_le hW)] using
      Complex.abs_im_le_norm ((x:ℂ)-w)
  unfold stieltjesPowerIntegrand
  rw [norm_pow,norm_inv]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
    ((inv_le_inv₀ (hb.trans_le (hW.trans h)) hb).mpr (hW.trans h)) _

private theorem measurable_stieltjesPowerIntegrand (k : ℕ) (w : ℂ) :
    Measurable (stieltjesPowerIntegrand k w) :=
  ((Complex.continuous_ofReal.sub continuous_const).measurable.inv).pow_const k

theorem integrable_stieltjesPowerIntegrand (μ : Measure ℝ) [IsFiniteMeasure μ]
    (k : ℕ) {w : ℂ} (hw : 0 < w.im) : Integrable (stieltjesPowerIntegrand k w) μ :=
  (integrable_const (w.im⁻¹^k)).mono' (measurable_stieltjesPowerIntegrand _ _).aestronglyMeasurable
    (ae_of_all _ (norm_stieltjesPowerIntegrand_le _ hw le_rfl))

private theorem hasDerivAt_stieltjesPowerIntegrand (k : ℕ) {w : ℂ} (hw : 0 < w.im) (x : ℝ) :
    HasDerivAt (fun z => stieltjesPowerIntegrand (k+1) z x)
      (((k+1:ℕ):ℂ)*stieltjesPowerIntegrand (k+2) w x) w := by
  have hz : (x:ℂ)-w ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub,neg_eq_zero] at hi
    exact hw.ne' hi
  have h₁ : HasDerivAt (fun z : ℂ => (x:ℂ)-z) (-1) w :=
    (hasDerivAt_id w).const_sub (x:ℂ)
  have h₂ := (h₁.fun_inv hz).pow (k+1)
  convert h₂ using 1
  · funext z
    simp only [stieltjesPowerIntegrand, Pi.pow_apply, inv_pow, one_div]
  simp only [stieltjesPowerIntegrand,Nat.add_sub_cancel,neg_neg,one_div,pow_succ,inv_pow]
  field_simp [hz]

theorem hasDerivAt_stieltjesPowerIntegral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (k : ℕ) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (stieltjesPowerIntegral μ (k+1))
      (((k+1:ℕ):ℂ)*stieltjesPowerIntegral μ (k+2) w) w := by
  let b := w.im/2
  have hb : 0 < b := half_pos hw
  have hBall (z : ℂ) (hz : z ∈ Metric.ball w b) : b ≤ z.im := by
    have h := (Complex.abs_im_le_norm (z-w)).trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
    rw [Complex.sub_im] at h
    have h := (abs_lt.mp h).1
    linarith only [h,show 2*b = w.im by dsimp only [b]; ring]
  let c := ((k+1:ℕ):ℂ)
  let C := ‖c‖*(b⁻¹)^(k+2)
  have hBound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball w b,
      ‖c*stieltjesPowerIntegrand (k+2) z x‖ ≤ C := ae_of_all _ fun x z hz => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_stieltjesPowerIntegrand_le _ hb (hBall z hz) x) (norm_nonneg _)
  have hMeas : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (stieltjesPowerIntegrand (k+1) z) μ :=
    Eventually.of_forall fun z => (measurable_stieltjesPowerIntegrand _ _).aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (fun x => c*stieltjesPowerIntegrand (k+2) w x) μ :=
    (measurable_stieltjesPowerIntegrand _ _).const_mul c |>.aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hb) hMeas
    (integrable_stieltjesPowerIntegrand μ _ hw) hMeas' hBound (integrable_const C)
    (ae_of_all _ fun x z hz => hasDerivAt_stieltjesPowerIntegrand k (hb.trans_le (hBall z hz)) x)).2
  rw [integral_const_mul] at h
  exact h

theorem iteratedDeriv_stieltjesTransform (μ : Measure ℝ) [IsFiniteMeasure μ]
    (k : ℕ) {w : ℂ} (hw : 0 < w.im) :
    iteratedDeriv k (stieltjesTransform μ) w =
      (k.factorial:ℂ)*stieltjesPowerIntegral μ (k+1) w := by
  induction k generalizing w with
  | zero => simp only [iteratedDeriv_zero,stieltjesTransform,Nat.factorial_zero,Nat.cast_one,one_mul]
  | succ k ih =>
    have hN : ∀ᶠ z in 𝓝 w, 0 < z.im :=
      Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hw)
    have hEq : iteratedDeriv k (stieltjesTransform μ) =ᶠ[𝓝 w]
        (fun z => (k.factorial:ℂ)*stieltjesPowerIntegral μ (k+1) z) :=
      hN.mono fun z hz => ih hz
    rw [iteratedDeriv_succ,hEq.deriv_eq,
      ((hasDerivAt_stieltjesPowerIntegral μ k hw).const_mul (k.factorial:ℂ)).deriv,
      Nat.factorial_succ,Nat.cast_mul]
    ring

theorem deriv_stieltjesTransform_eq_inverseSquare (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℂ} (hw : 0 < w.im) :
    deriv (stieltjesTransform μ) w = stieltjesInverseSquareIntegral μ w := by
  simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul] using!
    iteratedDeriv_stieltjesTransform μ 1 hw

theorem stieltjesTransform_im (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℂ} (hw : 0 < w.im) :
    (stieltjesTransform μ w).im = w.im * ∫ x, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ := by
  have h := integral_im (integrable_stieltjesPowerIntegrand μ 1 hw)
  change (∫ x, (stieltjesPowerIntegrand 1 w x).im ∂μ) = (stieltjesTransform μ w).im at h
  rw [← h]
  have he (x : ℝ) : (stieltjesPowerIntegrand 1 w x).im =
      w.im*(stieltjesQuadraticDenominator w x)⁻¹ := by
    simp only [stieltjesPowerIntegrand,pow_one,Complex.inv_im,Complex.sub_im,
      Complex.ofReal_im,zero_sub,neg_neg,normSq_sub_real_eq_stieltjesQuadraticDenominator,div_eq_mul_inv]
  simp_rw [he]
  rw [integral_const_mul]

theorem stieltjes_integral_inv_denominator_eq_of_real_characteristic
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im)
    {τ : ℝ} (hτ : 0 < τ) (hIm : (w-(τ:ℂ)*stieltjesTransform μ w).im = 0) :
    (∫ x, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ) = τ⁻¹ := by
  rw [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    stieltjesTransform_im μ hw] at hIm
  have h : w.im = τ*(w.im * ∫ x, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ) := sub_eq_zero.mp hIm
  apply mul_left_cancel₀ (mul_ne_zero hτ.ne' hw.ne')
  calc
    _ = w.im := by linarith only [h]
    _ = _ := by rw [mul_right_comm,mul_inv_cancel₀ hτ.ne',one_mul]

theorem norm_iteratedDeriv_stieltjesTransform_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im)
    {τ : ℝ} (hτ : 0 < τ)
    (hIm : (w-(τ:ℂ)*stieltjesTransform μ w).im = 0) (k : ℕ) :
    ‖iteratedDeriv (k+1) (stieltjesTransform μ) w‖ ≤ ((k+1).factorial:ℝ)/(τ*w.im^k) := by
  rw [iteratedDeriv_stieltjesTransform μ _ hw,norm_mul,Complex.norm_natCast]
  have hSquare (x : ℝ) : ‖stieltjesPowerIntegrand 2 w x‖ = (stieltjesQuadraticDenominator w x)⁻¹ := by
    rw [stieltjesPowerIntegrand,norm_pow,norm_inv,inv_pow,Complex.sq_norm,
      normSq_sub_real_eq_stieltjesQuadraticDenominator]
  have hBound (x : ℝ) : ‖stieltjesPowerIntegrand (k+1+1) w x‖ ≤
      (w.im⁻¹)^k*(stieltjesQuadraticDenominator w x)⁻¹ := by
    have hNorm := norm_stieltjesPowerIntegrand_le k hw le_rfl x
    have hPred : stieltjesPowerIntegrand (k+1+1) w x =
        stieltjesPowerIntegrand k w x*stieltjesPowerIntegrand 2 w x := by
      rw [show k+1+1 = k+2 by omega]
      simp only [stieltjesPowerIntegrand,pow_add]
    rw [hPred,norm_mul,hSquare x]
    exact mul_le_mul_of_nonneg_right hNorm (by rw [← hSquare x]; exact norm_nonneg _)
  have hA : Integrable (fun x => (w.im⁻¹)^k*(stieltjesQuadraticDenominator w x)⁻¹) μ := by
    have hf := (integrable_stieltjesPowerIntegrand μ 2 hw).norm
    simp_rw [hSquare] at hf
    exact hf.const_mul _
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_stieltjesPowerIntegrand μ _ hw).norm hA hBound)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [integral_const_mul,stieltjes_integral_inv_denominator_eq_of_real_characteristic μ hw hτ hIm,
    inv_pow,div_eq_mul_inv,mul_inv_rev]

end

end AggarwalHuang
