import AggarwalHuang.StieltjesSubordinationBoundary

/-!
# The transform given by the semicircle subordination equation
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def semicircleSubordinationTransform
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) : ℂ → ℂ :=
  stieltjesTransform μ ∘ stieltjesSubordination μ hμ hτ

theorem continuous_semicircleSubordinationTransform
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (semicircleSubordinationTransform μ hμ hτ) := by
  apply continuousOn_univ.mp
  exact (lipschitzOnWith_stieltjesTransform_closedPoints μ hμ hτ).continuousOn.comp
    (continuous_stieltjesSubordination μ hμ hτ).continuousOn (fun z _ =>
      ⟨(stieltjesSubordinationReal μ hμ hτ z,z.im),
       (stieltjesSubordination_eq_closedPoint μ hμ hτ z).symm⟩)

theorem stieltjesSubordination_im_pos
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 < z.im) : 0 < (stieltjesSubordination μ hμ hτ z).im := by
  rw [stieltjesSubordination,if_pos hz]
  exact (admissible_stieltjesInteriorPoint μ hμ hτ _ hz).1

theorem differentiableOn_semicircleSubordinationTransform
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    DifferentiableOn ℂ (semicircleSubordinationTransform μ hμ hτ) {z | 0 < z.im} := by
  intro z hz
  have h := hasDerivAt_stieltjesPowerIntegral μ 0 (stieltjesSubordination_im_pos μ hμ hτ hz)
  exact (h.differentiableAt.comp z (hasDerivAt_stieltjesSubordination μ hμ hτ hz).differentiableAt).differentiableWithinAt

theorem norm_semicircleSubordinationTransform_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    ‖semicircleSubordinationTransform μ hμ hτ z‖ ≤ (τ⁻¹+μ.real univ)/2 := by
  obtain ⟨_,hI,hJ⟩ := admissible_stieltjesClosedPoint μ hμ hτ
    (stieltjesSubordinationReal μ hμ hτ z) z.im
  unfold semicircleSubordinationTransform
  rw [Function.comp_apply,stieltjesSubordination_eq_closedPoint μ hμ hτ z]
  exact norm_stieltjesTransform_le_of_square_bound μ hI hJ

theorem stieltjesSubordination_sub_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    stieltjesSubordination μ hμ hτ z-z = (τ:ℂ)*semicircleSubordinationTransform μ hμ hτ z := by
  have h := stieltjesCharacteristic_subordination_eq μ hμ hτ hz
  change stieltjesSubordination μ hμ hτ z-(τ:ℂ)*semicircleSubordinationTransform μ hμ hτ z = z at h
  exact sub_eq_of_eq_add (by linear_combination h)

theorem norm_stieltjesSubordination_sub_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    ‖stieltjesSubordination μ hμ hτ z-z‖ ≤ τ*((τ⁻¹+μ.real univ)/2) := by
  rw [stieltjesSubordination_sub_eq μ hμ hτ hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ.le]
  exact mul_le_mul_of_nonneg_left (norm_semicircleSubordinationTransform_le μ hμ hτ z) hτ.le

theorem im_semicircleSubordinationTransform_ofReal
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (semicircleSubordinationTransform μ hμ hτ (x:ℂ)).im =
      (stieltjesSubordination μ hμ hτ (x:ℂ)).im / τ := by
  have he := congrArg Complex.im (stieltjesSubordination_sub_eq μ hμ hτ (z := (x:ℂ)) (by simp))
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero] at he
  exact (eq_div_iff hτ.ne').mpr (by rw [mul_comm]; exact he.symm)

theorem stieltjesSubordination_im_ge
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 < z.im) : z.im ≤ (stieltjesSubordination μ hμ hτ z).im := by
  have h := congrArg Complex.im (stieltjesSubordination_sub_eq μ hμ hτ hz.le)
  have hw := stieltjesSubordination_im_pos μ hμ hτ hz
  have hIm : 0 ≤ (semicircleSubordinationTransform μ hμ hτ z).im := by
    unfold semicircleSubordinationTransform
    rw [Function.comp_apply,stieltjesTransform_im μ hw]
    exact mul_nonneg hw.le (integral_nonneg fun x => inv_nonneg.mpr (by unfold stieltjesQuadraticDenominator; positivity))
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at h
  linarith only [h,mul_nonneg hτ.le hIm]

private theorem admissible_stieltjesCharacteristic_im_pos
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ) {w : ℂ}
    (hw : 0 < w.im) (hF : 0 < (stieltjesCharacteristic μ τ w).im) :
    (∀ᵐ x : ℝ ∂μ, (x:ℂ)-w ≠ 0) ∧ Integrable (fun x : ℝ => ‖((x:ℂ)-w)⁻¹‖^2) μ ∧
      (∫ x, ‖((x:ℂ)-w)⁻¹‖^2 ∂μ) < τ⁻¹ := by
  refine ⟨ae_of_all _ (fun x h => ?_),?_,?_⟩
  · have hi := congrArg Complex.im h
    simp [Complex.sub_im,hw.ne'] at hi
  · simpa only [stieltjesPowerIntegrand,norm_pow,Pi.norm_def] using
      (integrable_stieltjesPowerIntegrand μ 2 hw).norm
  · simp_rw [norm_stieltjes_resolvent_sq]
    rw [stieltjesCharacteristic,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero,stieltjesTransform_im μ hw] at hF
    rw [← one_div,lt_div_iff₀ hτ]
    by_contra! h
    have h' := (mul_le_mul_of_nonneg_left h hw.le)
    nlinarith only [hF,h']

theorem injOn_stieltjesCharacteristic
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ) :
    InjOn (stieltjesCharacteristic μ τ) {w | 0 < w.im ∧ 0 < (stieltjesCharacteristic μ τ w).im} := by
  rintro a ⟨ha,hFa⟩ b ⟨hb,hFb⟩ he
  obtain ⟨ha₀,haI,haJ⟩ := admissible_stieltjesCharacteristic_im_pos μ hτ ha hFa
  obtain ⟨hb₀,hbI,hbJ⟩ := admissible_stieltjesCharacteristic_im_pos μ hτ hb hFb
  let K := max (∫ x : ℝ, ‖((x:ℂ)-a)⁻¹‖^2 ∂μ) (∫ x : ℝ, ‖((x:ℂ)-b)⁻¹‖^2 ∂μ)
  have hK : K < τ⁻¹ := max_lt haJ hbJ
  have hL := norm_stieltjesTransform_sub_le_of_square_bounds μ ha₀ hb₀ haI hbI
    (C := K) (le_max_left _ _) (le_max_right _ _)
  have he' : b-a = (τ:ℂ)*(stieltjesTransform μ b-stieltjesTransform μ a) := by
    simp only [stieltjesCharacteristic] at he
    linear_combination -he
  have hN := congrArg norm he'
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ.le] at hN
  by_contra hn
  have hP : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  have hM := mul_le_mul_of_nonneg_left hL hτ.le
  rw [← hN,← mul_assoc] at hM
  have hC : τ*K < 1 := (mul_lt_mul_of_pos_left hK hτ).trans_eq (mul_inv_cancel₀ hτ.ne')
  exact ((mul_lt_mul_of_pos_right hC hP).not_ge) (by simpa only [one_mul] using hM)

theorem stieltjesSubordination_characteristic_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {w : ℂ} (hw : 0 < w.im) (hF : 0 < (stieltjesCharacteristic μ τ w).im) :
    stieltjesSubordination μ hμ hτ (stieltjesCharacteristic μ τ w) = w := by
  have he := stieltjesCharacteristic_subordination_eq μ hμ hτ hF.le
  exact injOn_stieltjesCharacteristic μ hτ
    ⟨stieltjesSubordination_im_pos μ hμ hτ hF,by rwa [he]⟩ ⟨hw,hF⟩ he

end

end AggarwalHuang
