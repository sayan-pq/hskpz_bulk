import AggarwalHuang.StieltjesMeasureUniqueness

/-!
# Mass and spatial scaling of the semicircle free convolution
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section

private theorem measurable_stieltjes_resolvent (w : ℂ) :
    Measurable (fun x : ℝ => ((x:ℂ)-w)⁻¹) :=
  (Complex.continuous_ofReal.sub continuous_const).measurable.inv

theorem stieltjesTransform_smul_map_mul
    (μ : Measure ℝ) (a : ℝ≥0) {b : ℝ} (w : ℂ) :
    stieltjesTransform (a • μ.map (fun x : ℝ => b*x)) ((b:ℂ)*w) =
      ((a:ℝ):ℂ)/(b:ℂ)*stieltjesTransform μ w := by
  have hMap : Measurable (fun x : ℝ => b*x) := measurable_const.mul measurable_id
  simp only [stieltjesTransform,stieltjesPowerIntegral,stieltjesPowerIntegrand,pow_one]
  rw [integral_smul_nnreal_measure,
    integral_map hMap.aemeasurable (measurable_stieltjes_resolvent _).aestronglyMeasurable]
  have he (x : ℝ) : (((b*x:ℝ):ℂ)-(b:ℂ)*w)⁻¹ = (b:ℂ)⁻¹*((x:ℂ)-w)⁻¹ := by
    rw [Complex.ofReal_mul,← mul_sub,mul_inv_rev,mul_comm]
  simp_rw [he,integral_const_mul]
  rw [NNReal.smul_def,Complex.real_smul]
  ring

private theorem smul_map_mul_ne_zero (μ : Measure ℝ) (hμ : μ ≠ 0) {a : ℝ≥0} (ha : 0 < a)
    (b : ℝ) : a • μ.map (fun x : ℝ => b*x) ≠ 0 := by
  apply Measure.measure_univ_ne_zero.mp
  have hMap : Measurable (fun x : ℝ => b*x) := measurable_const.mul measurable_id
  rw [Measure.coe_nnreal_smul_apply,Measure.map_apply hMap MeasurableSet.univ,preimage_univ]
  exact mul_ne_zero (by simp [ha.ne']) (Measure.measure_univ_ne_zero.mpr hμ)

private theorem ae_bound_smul_map_mul (μ : Measure ℝ) (a : ℝ≥0) {b R : ℝ} (hb : 0 < b)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) : ∀ᵐ x : ℝ ∂(a • μ.map (fun y : ℝ => b*y)), |x| ≤ b*R := by
  apply Measure.ae_smul_measure (c := a)
  have hMap : Measurable (fun x : ℝ => b*x) := measurable_const.mul measurable_id
  rw [ae_map_iff hMap.aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)]
  filter_upwards [hR] with x hx
  rw [abs_mul,abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left hx hb.le

/-- The mass and height dilation in Remarks 4.14 and 4.15. The variance changes
by the square of the height dilation divided by the mass multiplier. -/
theorem semicircleFreeConvolutionMeasure_smul_map_mul
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {a : ℝ≥0} (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
    let μ' : Measure ℝ := a • μ.map (fun x : ℝ => b*x)
    let τ' := τ*b^2/(a:ℝ)
    letI : IsFiniteMeasure (μ.map (fun x : ℝ => b*x)) := Measure.isFiniteMeasure_map _ _
    semicircleFreeConvolutionMeasure μ' (smul_map_mul_ne_zero μ hμ ha b)
      (show 0 < τ' by dsimp only [τ']; positivity) =
      a • (semicircleFreeConvolutionMeasure μ hμ hτ).map (fun x : ℝ => b*x) := by
  intro μ' τ'
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  letI : IsFiniteMeasure (ν.map (fun x : ℝ => b*x)) := Measure.isFiniteMeasure_map _ _
  have hτ' : 0 < τ' := by dsimp only [τ']; positivity
  symm
  apply eq_semicircleFreeConvolutionMeasure_of_stieltjes_characteristic μ' _
    (smul_map_mul_ne_zero μ hμ ha b) hτ' (ae_bound_smul_map_mul μ a hb hR)
  intro w' hw' hF'
  let w := w'/(b:ℂ)
  have he : (b:ℂ)*w = w' := by
    have hb₀ : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    dsimp only [w]
    field_simp
  have hw : 0 < w.im := by
    have h := congrArg Complex.im he
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] at h
    apply (mul_pos_iff_of_pos_left hb).mp
    rwa [h]
  have hC : stieltjesCharacteristic μ' τ' w' = (b:ℂ)*stieltjesCharacteristic μ τ w := by
    rw [← he,stieltjesCharacteristic,stieltjesCharacteristic,show μ' = a • μ.map (fun x : ℝ => b*x) from rfl,
      stieltjesTransform_smul_map_mul μ a]
    push_cast [τ']
    have haC : ((a:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr ha).ne'
    have hbC : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp
  have hF : 0 < (stieltjesCharacteristic μ τ w).im := by
    rw [hC,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] at hF'
    exact (mul_pos_iff_of_pos_left hb).mp hF'
  rw [hC,stieltjesTransform_smul_map_mul ν a,
    stieltjesTransform_semicircleFreeConvolutionMeasure_characteristic μ hμ hτ hR hw hF,
    ← he,stieltjesTransform_smul_map_mul μ a]

end

end AggarwalHuang
