import AggarwalHuang.StieltjesConvolutionIdentification

/-!
# Total mass under semicircle free convolution
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

private theorem norm_scaled_stieltjesTransform_sub_mass_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] {R C η : ℝ} (hη : 0 < η)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {w : ℂ} (hw : η ≤ w.im)
    (hC : ‖w-(η:ℂ)*Complex.I‖ ≤ C) :
    ‖(η:ℂ)*stieltjesTransform μ w-(μ.real univ:ℂ)*Complex.I‖ ≤ (R+C)*η⁻¹*μ.real univ := by
  have hPositive := hη.trans_le hw
  have hI : Integrable (fun x : ℝ => ((x:ℂ)-w)⁻¹) μ := by
    have h := integrable_stieltjesPowerIntegrand μ 1 hPositive
    change Integrable (fun x : ℝ => ((x:ℂ)-w)⁻¹^1) μ at h
    simpa only [pow_one] using h
  have hE : (η:ℂ)*stieltjesTransform μ w-(μ.real univ:ℂ)*Complex.I =
      ∫ x : ℝ, (η:ℂ)*((x:ℂ)-w)⁻¹-Complex.I ∂μ := by
    rw [integral_sub (hI.const_mul _) (integrable_const _),integral_const_mul,integral_const,
      Complex.real_smul]
    simp only [stieltjesTransform,stieltjesPowerIntegral,stieltjesPowerIntegrand,pow_one]
  rw [hE]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hR] with x hx
  have hD : η ≤ ‖(x:ℂ)-w‖ := hw.trans (by
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hPositive]
      using (Complex.abs_im_le_norm ((x:ℂ)-w)))
  have hN : (x:ℂ)-w ≠ 0 := norm_pos_iff.mp (hη.trans_le hD)
  have he : (η:ℂ)*((x:ℂ)-w)⁻¹-Complex.I =
      (-Complex.I)*((x:ℂ)-(w-(η:ℂ)*Complex.I))*((x:ℂ)-w)⁻¹ := by
    field_simp [hN]
    rw [show (x:ℂ)-(w-(η:ℂ)*Complex.I) = ((x:ℂ)-w)+(η:ℂ)*Complex.I by ring,
      mul_add,mul_left_comm Complex.I (η:ℂ) Complex.I,Complex.I_mul_I,mul_neg_one]
    ring
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_inv]
  have hB : ‖(x:ℂ)-(w-(η:ℂ)*Complex.I)‖ ≤ R+C :=
    (norm_sub_le _ _).trans (add_le_add (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx) hC)
  exact mul_le_mul hB ((inv_le_inv₀ (hη.trans_le hD) hη).mpr hD)
    (inv_nonneg.mpr (norm_nonneg _)) ((norm_nonneg _).trans hB)

private theorem tendsto_scaled_stieltjesTransform_of_vertical_displacement
    (μ : Measure ℝ) [IsFiniteMeasure μ] {R C : ℝ}
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (w : ℝ → ℂ)
    (hw : ∀ η > (0:ℝ), η ≤ (w η).im ∧ ‖w η-(η:ℂ)*Complex.I‖ ≤ C) :
    Tendsto (fun η : ℝ => (η:ℂ)*stieltjesTransform μ (w η)) atTop (𝓝 ((μ.real univ:ℂ)*Complex.I)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hT : Tendsto (fun η : ℝ => (R+C)*η⁻¹*μ.real univ) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (tendsto_inv_atTop_zero.const_mul (R+C)).mul_const (μ.real univ)
  have hSmall : ∀ᶠ η : ℝ in atTop, (R+C)*η⁻¹*μ.real univ < ε := hT.eventually_lt_const hε
  filter_upwards [eventually_gt_atTop (0:ℝ),hSmall] with η hη hBounds
  obtain ⟨hIm,hD⟩ := hw η hη
  rw [dist_eq_norm]
  exact (norm_scaled_stieltjesTransform_sub_mass_le μ hη hR hIm hD).trans_lt hBounds

/-- Semicircle free convolution preserves the total mass, including for finite input measures
that are not normalized to probability. -/
theorem semicircleFreeConvolutionMeasure_univ
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) : semicircleFreeConvolutionMeasure μ hμ hτ univ = μ univ := by
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  let z (η : ℝ) : ℂ := (η:ℂ)*Complex.I
  have hz (η : ℝ) : (z η).im = η := by simp [z,Complex.mul_im]
  obtain ⟨S,hS⟩ := ae_supportBound_semicircleFreeConvolutionMeasure μ hμ hτ hR
  have hν := tendsto_scaled_stieltjesTransform_of_vertical_displacement ν (C := 0) hS z
    (fun η _ => by rw [hz]; exact ⟨le_rfl,by simp [z]⟩)
  let w := stieltjesSubordination μ hμ hτ ∘ z
  have hM := tendsto_scaled_stieltjesTransform_of_vertical_displacement μ
    (C := τ*((τ⁻¹+μ.real univ)/2)) hR w (fun η hη => by
      have hPos : 0 < (z η).im := (hz η).symm ▸ hη
      exact ⟨(hz η).symm.le.trans (stieltjesSubordination_im_ge μ hμ hτ hPos),
        norm_stieltjesSubordination_sub_le μ hμ hτ hPos.le⟩)
  have hE : (fun η : ℝ => (η:ℂ)*stieltjesTransform ν (z η)) =ᶠ[atTop]
      (fun η : ℝ => (η:ℂ)*stieltjesTransform μ (w η)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
    have hPos : 0 < (z η).im := (hz η).symm ▸ hη
    rw [show stieltjesTransform ν (z η) = semicircleSubordinationTransform μ hμ hτ (z η) from
      stieltjesTransform_semicircleFreeConvolutionMeasure_eq μ hμ hτ hR hPos]
    rfl
  have hLim := tendsto_nhds_unique (hν.congr' hE) hM
  have hMRe : ν.real univ = μ.real univ := by
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_one,mul_zero,add_zero] using congrArg Complex.im hLim
  change ν univ = μ univ
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν univ),
    ENNReal.ofReal_toReal (measure_ne_top μ univ)] using congrArg ENNReal.ofReal hMRe

end

end AggarwalHuang
