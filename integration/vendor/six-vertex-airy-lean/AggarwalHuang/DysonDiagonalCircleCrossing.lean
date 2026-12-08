import AggarwalHuang.DysonLagrangeCircleCrossing
import AggarwalHuang.DysonCenteredKernelPhase

/-!
# The density term from a line crossing the circular Dyson contour
-/

namespace AggarwalHuang

open Complex Set MeasureTheory Metric Polynomial ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

/-- Crossing the circle on the diagonal contributes the interval of
vertical coordinates between its two intersections with the line. -/
theorem dysonDeformedKernel_diag_eq_circleCrossing {n : ℕ} [Nonempty (Fin n)]
    {t r v : ℝ} (ht : 0 < t) (hr : 0 < r) (hv : 0 < v)
    {x : Fin n → ℝ} (hx : StrictMono x) (hX : ∀ i, |x i| < r)
    (y u : ℝ) (hR : r^2=u^2+v^2) :
    let B := (Real.sqrt (2*Real.pi*t))⁻¹
    let J (a : ℝ) := (2*Real.pi*I:ℂ)⁻¹*∮ z in C((0:ℂ),r),
      let w := (u:ℂ)+(a:ℂ)*I
      Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z)/(w-z)
    Integrable J volume ∧
      (dysonDeformedKernel t x y y:ℂ) = ((B^2:ℝ):ℂ)*(∫ a, J a)+((2*v*B^2:ℝ):ℂ) := by
  classical
  intro B J
  let W (a : ℝ) := (u:ℂ)+(a:ℂ)*I
  let A (z : ℂ) := complexHeatDensity t ((y:ℂ)-z)
  let p (i : Fin n) := (dysonLagrangePolynomial x i).map Complex.ofRealHom
  let H (i : Fin n) (a : ℝ) := gaussianInverseHeatIntegrand (p i) t y (W a)*(heatDensity t (y-x i):ℂ)
  let S (a : ℝ) := ∑ i, H i a
  let χ : ℝ → ℂ := (Ioo (-v) v).indicator (fun _ => 1)
  have hB : 0 < B := by unfold B; positivity
  have hZ : (2*Real.pi*I:ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hX' (i : Fin n) : (x i:ℂ) ∈ ball 0 r := by
    simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hX i
  have hIm (a : ℝ) : (W a).im=a := by simp [W,Complex.add_im,Complex.mul_im]
  have hNorm (a : ℝ) : ‖W a‖^2 = u^2+a^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hIm,show (W a).re=u by simp [W,Complex.add_re,Complex.mul_re]]
    ring
  have hBall (a : ℝ) : W a ∈ ball 0 r ↔ a ∈ Ioo (-v) v := by
    rw [Metric.mem_ball,dist_zero_right]
    have hSq : ‖W a‖ < r ↔ ‖W a‖^2 < r^2 :=
      ⟨fun h => pow_lt_pow_left₀ h (norm_nonneg _) (by decide),
        fun h => lt_of_not_ge fun hn => h.not_ge (pow_le_pow_left₀ hr.le hn _)⟩
    rw [hSq,hNorm,hR]
    constructor
    · intro h
      have h' : a^2 < v^2 := by linarith only [h]
      exact ⟨by by_contra! h; nlinarith only [h',mul_nonneg (sub_nonneg.mpr (show v ≤ -a by linarith)) (show 0 ≤ v-a by linarith)],
        by by_contra! h; nlinarith only [h',mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+v by linarith)]⟩
    · intro h
      have hS := mul_pos (sub_pos.mpr h.2) (show 0 < v+a by linarith [h.1])
      nlinarith only [hS]
  have hSphere (a : ℝ) (h₁ : a ≠ v) (h₂ : a ≠ -v) : W a ∉ sphere 0 r := by
    intro he
    have hS : ‖W a‖ = r := by simpa [Metric.mem_sphere,dist_zero_right] using he
    have h := hNorm a
    rw [hS,hR] at h
    have hz : (a-v)*(a+v)=0 := by linarith only [h,show (a-v)*(a+v)=a^2-v^2 by ring]
    exact (mul_ne_zero (sub_ne_zero.mpr h₁) (by intro h; exact h₂ (by linarith))) hz
  have hNode (a : ℝ) (ha : a ≠ 0) (i : Fin n) : W a ≠ (x i:ℂ) := by
    intro h
    apply ha
    simpa only [hIm,Complex.ofReal_im] using congrArg Complex.im h
  have hContA : Differentiable ℂ A :=
    (differentiable_complexHeatDensity t).comp (differentiable_id.const_sub (y:ℂ))
  let P (a : ℝ) := Complex.exp (((W a)-(y:ℂ))^2/((2*t:ℝ):ℂ))
  have hCancel (a : ℝ) : A (W a)*P a = (B:ℂ) := by
    unfold A P complexHeatDensity
    rw [mul_assoc,← Complex.exp_add]
    have he : -((y:ℂ)-W a)^2/(2*(t:ℂ)) + (W a-(y:ℂ))^2/((2*t:ℝ):ℂ)=0 := by
      push_cast
      ring
    rw [he,Complex.exp_zero,mul_one]
  have hIntH (i : Fin n) : Integrable (H i) volume :=
    (integrable_gaussianInverseHeatIntegrand_vertical (p i) ht y u).mul_const _
  have hIntS : Integrable S volume := integrable_finset_sum _ (fun i _ => hIntH i)
  have hIntχ : Integrable χ volume := by
    apply (integrable_indicator_iff measurableSet_Ioo).2
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hEq : S =ᵐ[volume] (fun a => (B:ℂ)*J a+(B:ℂ)*χ a) := by
    have hNe (q : ℝ) : ∀ᵐ a : ℝ ∂(volume : Measure ℝ), a ≠ q := by
      rw [ae_iff]
      simpa using (measure_singleton q : (volume : Measure ℝ) {q}=0)
    filter_upwards [hNe 0,hNe v,hNe (-v)] with a ha ha₁ ha₂
    let G (z : ℂ) := A z*(dysonStartingPolynomial x).eval (W a)/
      ((W a-z)*(dysonStartingPolynomial x).eval z)
    have hG : (∮ z in C((0:ℂ),r), G z)*P a =
        (2*Real.pi*I:ℂ)*(S a-(B:ℂ)*χ a) := by
      unfold G dysonStartingPolynomial
      rw [circleIntegral_lagrangeInterpolation_off_circle (x := fun i => (x i:ℂ))
        (Complex.ofReal_injective.comp hx.injective)
        hr hX' (hSphere a ha₁ ha₂) (hNode a ha) hContA,hBall,mul_assoc,sub_mul]
      have hSum : (∑ i : Fin n, (Lagrange.basis Finset.univ (fun j => (x j:ℂ)) i).eval (W a)*
          A (x i:ℂ))*P a = S a := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [← map_dysonLagrangePolynomial]
        dsimp only [A,H,gaussianInverseHeatIntegrand,p,P]
        rw [← Complex.ofReal_sub,complexHeatDensity_ofReal]
        ring
      rw [hSum]
      by_cases hI : a ∈ Ioo (-v) v
      · rw [if_pos hI,hCancel,show χ a=1 from indicator_of_mem hI _,mul_one]
      · have hz : χ a=0 := indicator_of_notMem hI _
        rw [if_neg hI,hz,zero_mul,mul_zero]
    have hPull : (∮ z in C((0:ℂ),r), G z)*P a =
        ∮ z in C((0:ℂ),r), G z*P a := by
      have h (z : ℂ) : G z*P a = P a • G z := by simp [smul_eq_mul,mul_comm]
      simp_rw [h,circleIntegral.integral_smul,smul_eq_mul,mul_comm]
    have hP : (∮ z in C((0:ℂ),r), G z*P a) =
        (B:ℂ)*(∮ z in C((0:ℂ),r), Complex.exp (finiteDysonPhase t y x (W a)-finiteDysonPhase t y x z)/(W a-z)) := by
      rw [← circleIntegral.integral_const_mul]
      apply circleIntegral.integral_congr hr.le
      intro z hz
      have hZ' : ‖z‖=r := by simpa [Metric.mem_sphere,dist_zero_right] using hz
      have hNeZ (i : Fin n) : z ≠ (x i:ℂ) := by
        intro h
        rw [h,Complex.norm_real,Real.norm_eq_abs] at hZ'
        exact (hX i).ne hZ'
      have hNZ : W a ≠ z := fun h => hSphere a ha₁ ha₂ (h.symm ▸ hz)
      exact dysonHeatContour_integrand_eq_phase x t y y (hNode a ha) hNeZ hNZ
    rw [hPull,hP] at hG
    let R := ∮ z in C((0:ℂ),r),
      Complex.exp (finiteDysonPhase t y x (W a)-finiteDysonPhase t y x z)/(W a-z)
    let z₀ : ℂ := 2*Real.pi*I
    have hRes : (B:ℂ)*R = z₀*(S a-(B:ℂ)*χ a) := hG
    have hbRes : (B:ℂ)*J a = S a-(B:ℂ)*χ a := by
      change (B:ℂ)*(z₀⁻¹*R) = _
      calc
        _ = z₀⁻¹*((B:ℂ)*R) := by ring
        _ = _ := by rw [hRes,← mul_assoc,inv_mul_cancel₀ (show z₀ ≠ 0 from hZ),one_mul]
    exact sub_eq_iff_eq_add.mp hbRes.symm
  have hB' : (B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hIntJ : Integrable J volume := by
    have h := (hIntS.sub (hIntχ.const_mul (B:ℂ))).const_mul (B:ℂ)⁻¹
    apply h.congr
    filter_upwards [hEq] with a ha
    change (B:ℂ)⁻¹*(S a-(B:ℂ)*χ a) = J a
    rw [ha,add_sub_cancel_right,← mul_assoc,inv_mul_cancel₀ hB',one_mul]
  refine ⟨hIntJ,?_⟩
  have hKernel : (dysonDeformedKernel t x y y:ℂ) = (B:ℂ)*∫ a, S a := by
    rw [dysonDeformedKernel_eq_complex_gaussian ht hx,integral_finset_sum _ (fun i _ => hIntH i),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_eval_imaginaryGaussian_eq_verticalLine _ ht y u,Complex.real_smul]
    change ((B:ℂ)*(∫ a, gaussianInverseHeatIntegrand (p i) t y (W a)))*
      (heatDensity t (y-x i):ℂ) = (B:ℂ)*∫ a, H i a
    unfold H
    rw [integral_mul_const,mul_assoc]
  have hInd : (∫ a, χ a) = ((2*v:ℝ):ℂ) := by
    unfold χ
    rw [integral_indicator measurableSet_Ioo,setIntegral_const,Measure.real,Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ v- -v),Complex.real_smul,Complex.ofReal_sub]
    push_cast
    ring
  have hJ : (∫ a, (B:ℂ)*J a) = (B:ℂ)*∫ a, J a := integral_const_mul _ J
  have hχ : (∫ a, (B:ℂ)*χ a) = (B:ℂ)*∫ a, χ a := integral_const_mul _ χ
  rw [hKernel,integral_congr_ae hEq,integral_add (hIntJ.const_mul _) (hIntχ.const_mul _),
    hJ,hχ,hInd]
  push_cast
  ring

end
end AggarwalHuang
