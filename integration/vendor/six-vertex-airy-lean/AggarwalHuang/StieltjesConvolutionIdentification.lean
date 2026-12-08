import AggarwalHuang.StieltjesConvolutionDensity
import AggarwalHuang.PoissonStieltjesTrace
import AggarwalHuang.UpperHalfPlaneTraceUniqueness

/-!
# Identification of the semicircle free convolution by its Stieltjes equation
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem norm_stieltjesTransform_le_of_distance_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℂ) {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ x : ℝ ∂μ, a ≤ ‖(x:ℂ)-w‖) : ‖stieltjesTransform μ w‖ ≤ a⁻¹*μ.real univ := by
  simp only [stieltjesTransform,stieltjesPowerIntegral,stieltjesPowerIntegrand,pow_one]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [h] with x hx
  rw [norm_inv]
  exact (inv_le_inv₀ (ha.trans_le hx) ha).mpr hx

theorem norm_stieltjesTransform_le_of_height
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} {a : ℝ} (ha : 0 < a) (h : a ≤ w.im) :
    ‖stieltjesTransform μ w‖ ≤ a⁻¹*μ.real univ := by
  apply norm_stieltjesTransform_le_of_distance_bound μ w ha
  refine ae_of_all _ fun x => h.trans ?_
  simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_nonneg (ha.le.trans h)]
    using (Complex.abs_im_le_norm ((x:ℂ)-w))

theorem norm_stieltjesTransform_le_of_real_far
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} {a R : ℝ} (ha : 0 < a)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (h : R+a ≤ |w.re|) :
    ‖stieltjesTransform μ w‖ ≤ a⁻¹*μ.real univ := by
  apply norm_stieltjesTransform_le_of_distance_bound μ w ha
  filter_upwards [hR] with x hx
  have hL : a ≤ |x-w.re| := by
    have hs := abs_sub_abs_le_abs_sub w.re x
    rw [abs_sub_comm w.re x] at hs
    linarith only [h,hx,hs]
  exact hL.trans (by simpa only [Complex.sub_re,Complex.ofReal_re] using
    Complex.abs_re_le_norm ((x:ℂ)-w))

private theorem semicircleSubordinationTransform_small_of_real_far
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ a R : ℝ} (hτ : 0 < τ)
    (ha : 0 < a) (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {z : ℂ} (hz : 0 ≤ z.im)
    (hZ : R+a+τ*((τ⁻¹+μ.real univ)/2) ≤ |z.re|) :
    ‖semicircleSubordinationTransform μ hμ hτ z‖ ≤ a⁻¹*μ.real univ := by
  let w := stieltjesSubordination μ hμ hτ z
  have hB : |z.re-w.re| ≤ τ*((τ⁻¹+μ.real univ)/2) := by
    rw [abs_sub_comm]
    exact (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w-z) :
      |w.re-z.re| ≤ ‖w-z‖).trans (norm_stieltjesSubordination_sub_le μ hμ hτ hz)
  have h : R+a ≤ |w.re| := by linarith only [hB,hZ,abs_sub_abs_le_abs_sub z.re w.re]
  exact norm_stieltjesTransform_le_of_real_far μ ha hR h

private theorem small_inverse_mul_of_large {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 ≤ c) :
    ∃ a > (0:ℝ), a⁻¹*c ≤ ε := by
  refine ⟨1+c/ε,by positivity,?_⟩
  rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < 1+c/ε)]
  field_simp [hε.ne']
  nlinarith only [hε]

/-- The density measure has the subordinated Stieltjes transform on the upper half-plane. -/
theorem stieltjesTransform_semicircleFreeConvolutionMeasure_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {z : ℂ} (hz : 0 < z.im) :
    stieltjesTransform (semicircleFreeConvolutionMeasure μ hμ hτ) z =
      semicircleSubordinationTransform μ hμ hτ z := by
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  let M := semicircleSubordinationTransform μ hμ hτ
  let ρ := semicircleConvolutionDensity μ hμ hτ
  let f : ℂ → ℂ := M-stieltjesTransform ν
  let p : ℂ → ℝ := fun w => (M w).im-poissonStieltjesTrace ρ w
  have hρ : Continuous ρ := continuous_semicircleConvolutionDensity μ hμ hτ
  have hdν : DifferentiableOn ℂ (stieltjesTransform ν) {w | 0 < w.im} :=
    fun w hw => (hasDerivAt_stieltjesPowerIntegral ν 0 hw).differentiableAt.differentiableWithinAt
  have hd : DifferentiableOn ℂ f {w | 0 < w.im} :=
    (differentiableOn_semicircleSubordinationTransform μ hμ hτ).sub hdν
  have hp : Continuous p := ((Complex.continuous_im.comp
    (continuous_semicircleSubordinationTransform μ hμ hτ)).sub
    (continuous_poissonStieltjesTrace hρ (norm_semicircleConvolutionDensity_le μ hμ hτ)))
  have hp_im (w : ℂ) (hw : 0 < w.im) : p w = (f w).im := by
    haveI : IsFiniteMeasure (volume.withDensity (fun x : ℝ => ENNReal.ofReal (ρ x))) := inferInstanceAs (IsFiniteMeasure ν)
    have h := poissonStieltjesTrace_eq_im_transform hρ
      (semicircleConvolutionDensity_nonneg μ hμ hτ) hw
    change (M w).im-poissonStieltjesTrace ρ w = (M w-stieltjesTransform ν w).im
    rw [h,Complex.sub_im]
    rfl
  have hp_real (x : ℝ) : p (x:ℂ) = 0 := by
    unfold p
    rw [poissonStieltjesTrace_ofReal]
    change (M (x:ℂ)).im-(M (x:ℂ)).im/Real.pi*Real.pi = 0
    rw [div_mul_cancel₀ _ Real.pi_ne_zero,sub_self]
  obtain ⟨S,hS⟩ := ae_supportBound_semicircleFreeConvolutionMeasure μ hμ hτ hR
  have hside (ε : ℝ) (hε : 0 < ε) :
      ∃ T : ℝ, ∀ w : ℂ, 0 < w.im → T ≤ |w.re| → ‖f w‖ ≤ ε := by
    obtain ⟨a,ha,hA⟩ := small_inverse_mul_of_large hε
      (add_nonneg (measureReal_nonneg (μ := μ) (s := univ)) (measureReal_nonneg (μ := ν) (s := univ)))
    refine ⟨max (R+a+τ*((τ⁻¹+μ.real univ)/2)) (S+a),fun w hw hW => ?_⟩
    have hM := semicircleSubordinationTransform_small_of_real_far μ hμ hτ ha hR hw.le
      ((le_max_left _ _).trans hW)
    have hν := norm_stieltjesTransform_le_of_real_far ν ha hS ((le_max_right _ _).trans hW)
    exact (norm_sub_le _ _).trans ((add_le_add hM hν).trans (by rwa [← mul_add]))
  have htop (ε : ℝ) (hε : 0 < ε) :
      ∃ H : ℝ, ∀ w : ℂ, 0 < w.im → H ≤ w.im → ‖f w‖ ≤ ε := by
    obtain ⟨a,ha,hA⟩ := small_inverse_mul_of_large hε
      (add_nonneg (measureReal_nonneg (μ := μ) (s := univ)) (measureReal_nonneg (μ := ν) (s := univ)))
    refine ⟨a,fun w hw hW => ?_⟩
    have hM := norm_stieltjesTransform_le_of_height μ ha (hW.trans
      (stieltjesSubordination_im_ge μ hμ hτ hw))
    have hν := norm_stieltjesTransform_le_of_height ν ha hW
    exact (norm_sub_le _ _).trans ((add_le_add hM hν).trans (by rwa [← mul_add]))
  exact (sub_eq_zero.mp (eq_zero_of_holomorphic_imaginaryTrace_eq_zero hd hp hp_im hp_real hside htop hz)).symm

/-- The Stieltjes characterization of semicircle free convolution in equation (4.8). -/
theorem stieltjesTransform_semicircleFreeConvolutionMeasure_characteristic
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {w : ℂ} (hw : 0 < w.im)
    (hF : 0 < (stieltjesCharacteristic μ τ w).im) :
    stieltjesTransform (semicircleFreeConvolutionMeasure μ hμ hτ) (stieltjesCharacteristic μ τ w) =
      stieltjesTransform μ w := by
  rw [stieltjesTransform_semicircleFreeConvolutionMeasure_eq μ hμ hτ hR hF,
    semicircleSubordinationTransform,Function.comp_apply,stieltjesSubordination_characteristic_eq μ hμ hτ hw hF]

end

end AggarwalHuang
