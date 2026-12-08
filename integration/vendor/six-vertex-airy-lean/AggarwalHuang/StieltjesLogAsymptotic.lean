import AggarwalHuang.StieltjesLogConvolution

/-!
# Normalization of the logarithmic-potential identity at imaginary infinity
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem tendsto_integral_arg_at_imaginary_infinity (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℂ) (h : Tendsto (fun η : ℝ => f η/(η:ℂ)) atTop (𝓝 Complex.I)) :
    Tendsto (fun η : ℝ => ∫ x : ℝ, Complex.arg (f η-(x:ℂ)) ∂μ) atTop
      (𝓝 (μ.real univ*(Real.pi/2))) := by
  rw [show μ.real univ*(Real.pi/2) = ∫ _ : ℝ, Real.pi/2 ∂μ by rw [integral_const,smul_eq_mul]]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi)
    (Eventually.of_forall fun η => (Complex.measurable_arg.comp
      (measurable_const.sub Complex.measurable_ofReal)).aestronglyMeasurable)
    (Eventually.of_forall fun η => ae_of_all _ fun x => Complex.abs_arg_le_pi _)
    (integrable_const _) ?_
  refine ae_of_all _ fun x => ?_
  have hX : Tendsto (fun η : ℝ => (x:ℂ)/(η:ℂ)) atTop (𝓝 0) := by
    have hR := tendsto_inv_atTop_zero.const_mul x
    simpa only [Complex.ofReal_zero,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,
      Function.comp_def,mul_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hR
  have hNorm : Tendsto (fun η : ℝ => (f η-(x:ℂ))/(η:ℂ)) atTop (𝓝 Complex.I) := by
    simpa only [sub_div,sub_zero] using h.sub hX
  have hSlit : Complex.I ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; right; simp
  have hA := (Complex.continuousAt_arg hSlit).tendsto.comp hNorm
  rw [Complex.arg_I] at hA
  apply hA.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  change Complex.arg ((f η-(x:ℂ))/(η:ℂ)) = _
  rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.arg_mul_real (inv_pos.mpr hη)]

theorem tendsto_stieltjesLogPotential_im_at_imaginary_infinity
    (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ} (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R)
    (f : ℝ → ℂ) (h : Tendsto (fun η : ℝ => f η/(η:ℂ)) atTop (𝓝 Complex.I))
    (hPos : ∀ η > (0:ℝ), 0 < (f η).im) :
    Tendsto (fun η : ℝ => (stieltjesLogPotential μ (f η)).im) atTop (𝓝 (μ.real univ*(Real.pi/2))) := by
  apply (tendsto_integral_arg_at_imaginary_infinity μ f h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have hI := integral_im (integrable_stieltjesLogKernel μ hR (hPos η hη))
  change (∫ x : ℝ, (Complex.log (f η-(x:ℂ))).im ∂μ) =
    (stieltjesLogPotential μ (f η)).im at hI
  simpa only [Complex.log_im] using hI

theorem tendsto_stieltjesSubordination_div_at_imaginary_infinity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun η : ℝ => stieltjesSubordination μ hμ hτ ((η:ℂ)*Complex.I)/(η:ℂ)) atTop (𝓝 Complex.I) := by
  let C := τ*((τ⁻¹+μ.real univ)/2)
  have hT : Tendsto (fun η : ℝ => C*η⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ),hT.eventually_lt_const hε] with η hη hBound
  have hb := norm_stieltjesSubordination_sub_le μ hμ hτ
    (show 0 ≤ ((η:ℂ)*Complex.I).im by simpa [Complex.mul_im] using hη.le)
  rw [dist_eq_norm]
  have he : stieltjesSubordination μ hμ hτ ((η:ℂ)*Complex.I)/(η:ℂ)-Complex.I =
      (stieltjesSubordination μ hμ hτ ((η:ℂ)*Complex.I)-(η:ℂ)*Complex.I)/(η:ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr hη.ne']
  rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg hη.le]
  exact ((div_le_div_of_nonneg_right hb hη.le).trans_lt (by simpa only [div_eq_mul_inv] using! hBound))

theorem im_semicircleLogPotentialDifference_eq_zero
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {z : ℂ} (hz : 0 < z.im) :
    (semicircleLogPotentialDifference μ hμ hτ z).im = 0 := by
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  obtain ⟨S,hS⟩ := ae_supportBound_semicircleFreeConvolutionMeasure μ hμ hτ hR
  let Z (η : ℝ) : ℂ := (η:ℂ)*Complex.I
  let W (η : ℝ) := stieltjesSubordination μ hμ hτ (Z η)
  have hZ (η : ℝ) : (Z η).im = η := by simp [Z,Complex.mul_im]
  have hZscale : Tendsto (fun η : ℝ => Z η/(η:ℂ)) atTop (𝓝 Complex.I) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
    dsimp only [Z]
    field_simp [Complex.ofReal_ne_zero.mpr hη.ne']
  have hNu := tendsto_stieltjesLogPotential_im_at_imaginary_infinity ν hS Z hZscale
    (fun η hη => by rwa [hZ])
  have hMu := tendsto_stieltjesLogPotential_im_at_imaginary_infinity μ hR W
    (tendsto_stieltjesSubordination_div_at_imaginary_infinity μ hμ hτ)
    (fun η hη => stieltjesSubordination_im_pos μ hμ hτ (by rwa [hZ]))
  have hM : Tendsto (fun η : ℝ => semicircleSubordinationTransform μ hμ hτ (Z η)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hB : Tendsto (fun η : ℝ => η⁻¹*μ.real univ) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (μ.real univ)
    filter_upwards [eventually_gt_atTop (0:ℝ),hB.eventually_lt_const hε] with η hη hb
    rw [dist_zero_right]
    exact (norm_stieltjesTransform_le_of_height μ hη
      ((hZ η).symm.le.trans (stieltjesSubordination_im_ge μ hμ hτ (by rwa [hZ])))).trans_lt hb
  have hQuadratic := Complex.continuous_im.continuousAt.tendsto.comp ((hM.pow 2).const_mul ((τ:ℂ)/2))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,Complex.zero_im] at hQuadratic
  have hLimit := (hNu.sub hMu).sub hQuadratic
  have hMass : ν.real univ = μ.real univ :=
    congrArg ENNReal.toReal (semicircleFreeConvolutionMeasure_univ μ hμ hτ hR)
  rw [hMass,sub_self,sub_zero] at hLimit
  have he : (fun η : ℝ => (stieltjesLogPotential ν (Z η)).im-
      (stieltjesLogPotential μ (W η)).im-((τ:ℂ)/2*(semicircleSubordinationTransform μ hμ hτ (Z η))^2).im) =ᶠ[atTop]
      (fun _ => (semicircleLogPotentialDifference μ hμ hτ z).im) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
    change (semicircleLogPotentialDifference μ hμ hτ (Z η)).im = _
    exact congrArg Complex.im (semicircleLogPotentialDifference_eq μ hμ hτ hR (by rwa [hZ]) hz)
  exact (tendsto_nhds_unique (hLimit.congr' he) tendsto_const_nhds).symm

end
end AggarwalHuang
