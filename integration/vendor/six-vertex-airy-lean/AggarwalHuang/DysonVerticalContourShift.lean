import AggarwalHuang.DeformedDysonContour
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shifting a vertical integral in the deformed Dyson formula
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped Interval NNReal Topology

noncomputable section

/-- An entire integrand can be moved across a vertical strip if its
horizontal caps vanish and the two vertical integrals converge. -/
theorem integral_verticalLine_eq_of_differentiable
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (b c : ℝ)
    {g : ℝ → ℝ} (hgi : Integrable g)
    (hNeg : Tendsto g atBot (𝓝 0)) (hPos : Tendsto g atTop (𝓝 0))
    (hBound : ∀ u ∈ [[b,c]], ∀ v : ℝ, ‖f ((u:ℂ)+(v:ℂ)*I)‖ ≤ g v) :
    (∫ v : ℝ, f ((b:ℂ)+(v:ℂ)*I)) = ∫ v : ℝ, f ((c:ℂ)+(v:ℂ)*I) := by
  let strong (u : ℝ) : AEStronglyMeasurable (fun v : ℝ => f ((u:ℂ)+(v:ℂ)*I)) volume :=
    (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hB : Integrable (fun v : ℝ => f ((b:ℂ)+(v:ℂ)*I)) :=
    hgi.mono' (strong b) (ae_of_all _ fun v => hBound b left_mem_uIcc v)
  have hC : Integrable (fun v : ℝ => f ((c:ℂ)+(v:ℂ)*I)) :=
    hgi.mono' (strong c) (ae_of_all _ fun v => hBound c right_mem_uIcc v)
  let d (n : ℕ) : ℝ := n
  have hd : Tendsto d atTop atTop := tendsto_natCast_atTop_atTop
  have hnd : Tendsto (fun n => -d n) atTop atBot := tendsto_neg_atTop_atBot.comp hd
  have hCap (v : ℝ) : ‖∫ u : ℝ in b..c, f ((u:ℂ)+(v:ℂ)*I)‖ ≤ g v*|c-b| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hBound u (uIoc_subset_uIcc hu) v)
  have hLow : Tendsto (fun n => ∫ u : ℝ in b..c, f ((u:ℂ)+((-d n:ℝ):ℂ)*I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hCap (-d n))
      (by simpa only [zero_mul, Function.comp_def] using (hNeg.comp hnd).mul_const |c-b|)
  have hUp : Tendsto (fun n => ∫ u : ℝ in b..c, f ((u:ℂ)+(d n:ℂ)*I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hCap (d n))
      (by simpa only [zero_mul, Function.comp_def] using (hPos.comp hd).mul_const |c-b|)
  have hLeft := intervalIntegral_tendsto_integral hB hnd hd
  have hRight := intervalIntegral_tendsto_integral hC hnd hd
  have hConv := ((hLow.sub hUp).add (hRight.const_mul I)).sub (hLeft.const_mul I)
  have hRect (n : ℕ) :
      (∫ u : ℝ in b..c, f ((u:ℂ)+((-d n:ℝ):ℂ)*I)) -
      (∫ u : ℝ in b..c, f ((u:ℂ)+(d n:ℂ)*I)) +
      I*(∫ v : ℝ in -d n..d n, f ((c:ℂ)+(v:ℂ)*I)) -
      I*(∫ v : ℝ in -d n..d n, f ((b:ℂ)+(v:ℂ)*I)) = 0 := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f
      ((b:ℂ)+((-d n:ℝ):ℂ)*I) ((c:ℂ)+(d n:ℂ)*I) hf.differentiableOn
    simpa only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,one_mul,mul_one,zero_add,
      add_zero,sub_zero,smul_eq_mul] using h
  have hZero : Tendsto (fun n : ℕ =>
      (∫ u : ℝ in b..c, f ((u:ℂ)+((-d n:ℝ):ℂ)*I)) -
      (∫ u : ℝ in b..c, f ((u:ℂ)+(d n:ℂ)*I)) +
      I*(∫ v : ℝ in -d n..d n, f ((c:ℂ)+(v:ℂ)*I)) -
      I*(∫ v : ℝ in -d n..d n, f ((b:ℂ)+(v:ℂ)*I))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (hRect n).symm)
  have hEq := tendsto_nhds_unique hConv hZero
  simp only [sub_self,zero_add] at hEq
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp hEq)).symm

def gaussianInverseHeatIntegrand (p : Polynomial ℂ) (t y : ℝ) (w : ℂ) : ℂ :=
  p.eval w * Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ))

private theorem gaussianInverseHeatIntegrand_strip_bound (p : Polynomial ℂ)
    {t : ℝ} (ht : 0 < t) (y b c : ℝ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ Tendsto g atBot (𝓝 0) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ u ∈ [[b,c]], ∀ v : ℝ, ‖gaussianInverseHeatIntegrand p t y ((u:ℂ)+(v:ℂ)*I)‖ ≤ g v := by
  let A := |b|+|c|+1
  let B := (2*t)⁻¹
  let C := Real.exp (B*(A+|y|)^2)
  let F (n : ℕ) (v : ℝ) := (1+|v|^n)*Real.exp (-B*v^2)
  let g (v : ℝ) := C*∑ i ∈ p.support, ‖p.coeff i‖*A^i*F i v
  have hB : 0 < B := inv_pos.mpr (mul_pos (by norm_num) ht)
  have hA : 0 < A := by dsimp [A]; positivity
  have hFi (i : ℕ) : Integrable (F i) := by
    have hp := integrable_rpow_mul_exp_neg_mul_sq hB (s := (i:ℝ))
      (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg i))
    simp only [F,add_mul,one_mul]
    apply (integrable_exp_neg_mul_sq hB).add
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)]
      using hp.norm
  have hF₀ (i : ℕ) : Tendsto (F i) (atBot ⊔ atTop) (𝓝 0) := by
    have hp := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hB (i:ℝ)
    have hg := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hB 0
    rw [cocompact_eq_atBot_atTop] at hp hg
    simp only [Real.rpow_natCast] at hp
    simp only [Real.rpow_zero,one_mul] at hg
    simpa only [F,add_mul,one_mul,zero_add] using hg.add hp
  refine ⟨g,(integrable_finsetSum _ fun i _ => (hFi i).const_mul _).const_mul C,?_,?_,?_⟩
  · have h := (tendsto_finsetSum p.support (fun i _ =>
      ((hF₀ i).mono_left le_sup_left).const_mul (‖p.coeff i‖*A^i))).const_mul C
    simpa only [mul_zero,Finset.sum_const_zero] using h
  · have h := (tendsto_finsetSum p.support (fun i _ =>
      ((hF₀ i).mono_left le_sup_right).const_mul (‖p.coeff i‖*A^i))).const_mul C
    simpa only [mul_zero,Finset.sum_const_zero] using h
  intro u hu v
  have hu' : |u| ≤ A-1 := by
    have hlo : -(|b|+|c|) ≤ min b c := le_min
      (by linarith [neg_abs_le b,abs_nonneg c]) (by linarith [neg_abs_le c,abs_nonneg b])
    have hup : max b c ≤ |b|+|c| := max_le
      (by linarith [le_abs_self b,abs_nonneg c]) (by linarith [le_abs_self c,abs_nonneg b])
    have hl := hlo.trans hu.1
    have hh := hu.2.trans hup
    apply abs_le.mpr
    dsimp only [A]
    constructor <;> linarith
  let w := (u:ℂ)+(v:ℂ)*I
  have hw : ‖w‖ ≤ |u|+|v| := by
    simpa only [w,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using
      norm_add_le (u:ℂ) ((v:ℂ)*I)
  have hPow (i : ℕ) : ‖w‖^i ≤ A^i*(1+|v|^i) := by
    by_cases hv : |v| ≤ 1
    · have h := pow_le_pow_left₀ (norm_nonneg w) (by linarith : ‖w‖ ≤ A) i
      exact h.trans (le_mul_of_one_le_right (pow_nonneg hA.le _)
        (le_add_of_nonneg_right (pow_nonneg (abs_nonneg v) _)))
    · have hv' : 1 ≤ |v| := (lt_of_not_ge hv).le
      have hSq : ‖w‖ ≤ A*|v| := by
        have hh := mul_nonneg (show 0 ≤ A-1 by
          dsimp only [A]
          linarith [abs_nonneg b,abs_nonneg c]) (sub_nonneg.mpr hv')
        nlinarith only [hh,hw,hu']
      have hE : A^i*(1+|v|^i) = A^i+(A*|v|)^i := by rw [mul_pow,mul_add,mul_one]
      rw [hE]
      exact (pow_le_pow_left₀ (norm_nonneg w) hSq i).trans
        (le_add_of_nonneg_left (pow_nonneg hA.le _))
  have hExp : ‖Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ))‖ ≤ C*Real.exp (-B*v^2) := by
    rw [Complex.norm_exp,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he : ((w-(y:ℂ))^2/((2*t:ℝ):ℂ)).re = ((u-y)^2-v^2)/(2*t) := by
      rw [Complex.div_ofReal_re]
      simp [w,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,
        Complex.add_im,Complex.sub_re,Complex.sub_im]
    have hA' : |u-y| ≤ A+|y| := (abs_sub _ _).trans (by linarith)
    have hSq := pow_le_pow_left₀ (abs_nonneg (u-y)) hA' 2
    rw [sq_abs] at hSq
    rw [he,div_eq_mul_inv,← show B = (2*t)⁻¹ from rfl]
    nlinarith only [mul_le_mul_of_nonneg_left hSq hB.le]
  change ‖p.eval w * Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ))‖ ≤ _
  rw [norm_mul]
  have hEval : ‖p.eval w‖ ≤ ∑ i ∈ p.support, ‖p.coeff i‖*(A^i*(1+|v|^i)) := by
    rw [eval_eq_sum,Polynomial.sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (hPow i) (norm_nonneg _)
  refine (mul_le_mul hEval hExp (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)).trans_eq ?_
  simp only [g,F,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- An integrable strip bound that also vanishes at both horizontal ends. -/
theorem exists_gaussianInverseHeatIntegrand_strip_bound (p : Polynomial ℂ)
    {t : ℝ} (ht : 0 < t) (y b c : ℝ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ Tendsto g atBot (𝓝 0) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ u ∈ [[b,c]], ∀ v : ℝ, ‖gaussianInverseHeatIntegrand p t y ((u:ℂ)+(v:ℂ)*I)‖ ≤ g v :=
  gaussianInverseHeatIntegrand_strip_bound p ht y b c

theorem integral_gaussianInverseHeatIntegrand_vertical_eq (p : Polynomial ℂ)
    {t : ℝ} (ht : 0 < t) (y b c : ℝ) :
    (∫ v : ℝ, gaussianInverseHeatIntegrand p t y ((b:ℂ)+(v:ℂ)*I)) =
      ∫ v : ℝ, gaussianInverseHeatIntegrand p t y ((c:ℂ)+(v:ℂ)*I) := by
  obtain ⟨g,hgi,hgn,hgp,hg⟩ := gaussianInverseHeatIntegrand_strip_bound p ht y b c
  apply integral_verticalLine_eq_of_differentiable _ b c hgi hgn hgp hg
  unfold gaussianInverseHeatIntegrand
  have hp : Differentiable ℂ (fun z : ℂ => p.eval z) := p.differentiable
  fun_prop

theorem integrable_gaussianInverseHeatIntegrand_vertical (p : Polynomial ℂ)
    {t : ℝ} (ht : 0 < t) (y b : ℝ) :
    Integrable (fun v : ℝ => gaussianInverseHeatIntegrand p t y ((b:ℂ)+(v:ℂ)*I)) := by
  obtain ⟨g,hgi,_,_,hg⟩ := gaussianInverseHeatIntegrand_strip_bound p ht y b b
  refine hgi.mono' ?_ (ae_of_all _ fun v => hg b left_mem_uIcc v)
  apply Continuous.aestronglyMeasurable
  unfold gaussianInverseHeatIntegrand
  have hp : Continuous (fun z : ℂ => p.eval z) := p.continuous
  fun_prop

theorem integral_eval_imaginaryGaussian_eq_verticalLine (p : Polynomial ℂ)
    {t : ℝ} (ht : 0 < t) (y b : ℝ) :
    (∫ a : ℝ, p.eval ((y:ℂ)+I*((Real.sqrt t*a:ℝ):ℂ)) ∂gaussianReal 0 1) =
      ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) •
        ∫ v : ℝ, gaussianInverseHeatIntegrand p t y ((b:ℂ)+(v:ℂ)*I) := by
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hMap : (gaussianReal 0 1).map (fun a : ℝ => s*a) = gaussianReal 0 t.toNNReal := by
    have h := gaussianReal_map_const_mul (μ := (0:ℝ)) (v := (1:ℝ≥0)) s
    rw [mul_zero, mul_one] at h
    exact h.trans (congrArg (gaussianReal 0)
      (NNReal.eq ((Real.sq_sqrt ht.le).trans (Real.coe_toNNReal _ ht.le).symm)))
  let F (v : ℝ) := p.eval ((y:ℂ)+I*(v:ℂ))
  have hF : Continuous F := p.continuous.comp
    (show Continuous (fun v : ℝ => (y:ℂ)+I*(v:ℂ)) by fun_prop)
  have hM : Measurable (fun a : ℝ => s*a) := measurable_const.mul measurable_id
  change (∫ a, F (s*a) ∂gaussianReal 0 1) = _
  rw [← integral_map hM.aemeasurable hF.aestronglyMeasurable,hMap,
    integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr ht).ne',
    ← integral_gaussianInverseHeatIntegrand_vertical_eq p ht y y b,
    ← integral_smul]
  congr 1
  funext v
  have hExp : ((y:ℂ)+(v:ℂ)*I-(y:ℂ))^2/((2*t:ℝ):ℂ) = ((-v^2/(2*t):ℝ):ℂ) := by
    rw [show (y:ℂ)+(v:ℂ)*I-(y:ℂ) = (v:ℂ)*I by ring,mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [gaussianInverseHeatIntegrand,hExp,← Complex.ofReal_exp]
  rw [gaussianPDFReal_def]
  simp only [F,Real.coe_toNNReal _ ht.le,sub_zero,Complex.real_smul,Complex.ofReal_mul]
  rw [mul_comm I (v:ℂ)]
  ring

set_option maxHeartbeats 800000 in
open Metric SixVertexJams.Dyson in
theorem dysonDeformedKernel_eq_shiftedVertical_circleIntegral {n : ℕ} [Nonempty (Fin n)]
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) (y z b : ℝ)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ∀ i, (x i:ℂ) ∈ ball c r)
    (hb : c.re+r < b) :
    (dysonDeformedKernel t x y z : ℂ) =
      ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) • ((2*Real.pi*I:ℂ)⁻¹ * ∫ a : ℝ,
        let w := (b:ℂ)+(a:ℂ)*I
        (∮ v in C(c,r), complexHeatDensity t ((z:ℂ)-v) *
          (dysonStartingPolynomial x).eval w / ((w-v)*(dysonStartingPolynomial x).eval v)) *
          Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ))) := by
  let w (a : ℝ) := (b:ℂ)+(a:ℂ)*I
  let p (i : Fin n) := (dysonLagrangePolynomial x i).map Complex.ofRealHom
  let H (i : Fin n) (a : ℝ) := gaussianInverseHeatIntegrand (p i) t y (w a) *
    (heatDensity t (z-x i):ℂ)
  have hInt (i : Fin n) : Integrable (H i) :=
    (integrable_gaussianInverseHeatIntegrand_vertical (p i) ht y b).mul_const _
  let f (v : ℂ) := complexHeatDensity t ((z:ℂ)-v)
  have hf : Differentiable ℂ f :=
    (differentiable_complexHeatDensity t).comp (differentiable_id.const_sub (z:ℂ))
  have hw (a : ℝ) : w a ∉ closedBall c r := by
    intro ha
    have hDist := mem_closedBall.mp ha
    rw [dist_eq_norm] at hDist
    have hRe : (w a-c).re = b-c.re := by simp [w,Complex.sub_re,Complex.add_re,Complex.mul_re]
    have hReal := Complex.re_le_norm (w a-c)
    rw [hRe] at hReal
    linarith
  have hContour (a : ℝ) :
      (∮ v in C(c,r), f v * (dysonStartingPolynomial x).eval (w a) /
          ((w a-v)*(dysonStartingPolynomial x).eval v)) *
        Complex.exp ((w a-(y:ℂ))^2/((2*t:ℝ):ℂ)) = (2*Real.pi*I:ℂ)*∑ i, H i a := by
    unfold dysonStartingPolynomial
    rw [circleIntegral_lagrangeInterpolation (x := fun i => (x i:ℂ))
      (Complex.ofReal_injective.comp hx.injective) hr hc
      (hw a) hf,mul_assoc,Finset.sum_mul]
    apply congrArg (fun v : ℂ => (2 * Real.pi * I : ℂ) * v)
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f,H,p,gaussianInverseHeatIntegrand]
    rw [map_dysonLagrangePolynomial,← Complex.ofReal_sub,complexHeatDensity_ofReal]
    ring
  rw [dysonDeformedKernel_eq_complex_gaussian ht hx]
  change (∑ i : Fin n, (∫ a : ℝ, (p i).eval ((y:ℂ)+I*((Real.sqrt t*a:ℝ):ℂ))
    ∂gaussianReal 0 1) * (heatDensity t (z-x i):ℂ)) = _
  have hTerm (i : Fin n) :
      (∫ a : ℝ, (p i).eval ((y:ℂ)+I*((Real.sqrt t*a:ℝ):ℂ)) ∂gaussianReal 0 1) *
        (heatDensity t (z-x i):ℂ) =
      ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) * (∫ a, H i a) := by
    rw [integral_eval_imaginaryGaussian_eq_verticalLine _ ht y b,Complex.real_smul,
      mul_assoc,← integral_mul_const]
  simp_rw [hTerm,Complex.real_smul]
  change (∑ i, ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) * (∫ a, H i a)) =
    ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) * ((2*Real.pi*I:ℂ)⁻¹ * ∫ a,
      (∮ v in C(c,r), f v * (dysonStartingPolynomial x).eval (w a) /
        ((w a-v)*(dysonStartingPolynomial x).eval v)) *
        Complex.exp ((w a-(y:ℂ))^2/((2*t:ℝ):ℂ)))
  simp_rw [hContour]
  have hPi : (2*Real.pi*I:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hInt i),integral_const_mul]
  congr 1
  rw [← mul_assoc,inv_mul_cancel₀ hPi,one_mul]

end

end AggarwalHuang
