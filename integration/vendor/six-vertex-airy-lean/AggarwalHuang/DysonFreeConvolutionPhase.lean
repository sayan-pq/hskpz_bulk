import AggarwalHuang.StieltjesConvolutionTailPhase
import AggarwalHuang.DysonSemicircleConvolution
import AggarwalHuang.DysonComplexSaddlePath

/-!
# The crossed Dyson count residue equals the actual free-convolution mass
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem integral_dysonEmpiricalLaw_complex {m : ℕ} (x : Fin (m+1) → ℝ) {f : ℝ → ℂ}
    (hf : Measurable f) :
    (∫ y, f y ∂(dysonEmpiricalLaw x : Measure ℝ)) = (∑ i, f (x i))/(criticalCount m:ℂ) := by
  rw [integral_dysonEmpiricalLaw_smul x hf.aestronglyMeasurable]
  simp only [Complex.real_smul, criticalCount]
  push_cast
  ring

/-- The imaginary saddle phase gives the exact deterministic count target, for arbitrary
initial configurations and every observation point. The initial support may have any number of components. -/
theorem im_finiteDysonPhase_eq_semicircleConvolution_tail {m : ℕ} (x : Fin (m+1) → ℝ)
    {t R : ℝ} (ht : 0 < t) (hR : ∀ i, |x i| ≤ R) (y : ℝ) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ (dysonEmpiricalLaw_ne_zero x) hτ
    let w := stieltjesSubordination μ (dysonEmpiricalLaw_ne_zero x) hτ (y:ℂ)
    (finiteDysonPhase t y x w).im = Real.pi*criticalCount m*ν.real (Ioi y) := by
  intro μ hτ ν w
  let τ := t*criticalCount m
  have he := semicircleFreeConvolutionMeasure_tail_eq_boundaryPhase μ (dysonEmpiricalLaw_ne_zero x)
    hτ (ae_bound_dysonEmpiricalLaw hR) y
  change Real.pi*ν.real (Ioi y) = (∫ z : ℝ, Complex.arg (w-(z:ℂ)) ∂μ)+
    ((w-(y:ℂ))^2/(2*(τ:ℂ))).im at he
  have hArg : (∫ z : ℝ, Complex.arg (w-(z:ℂ)) ∂μ) =
      (∑ i, Complex.arg (w-(x i:ℂ)))/criticalCount m := by
    exact integral_dysonEmpiricalLaw x (Complex.measurable_arg.comp (measurable_const.sub Complex.measurable_ofReal))
  rw [hArg] at he
  have hQ : (criticalCount m:ℂ)*((w-(y:ℂ))^2/(2*(τ:ℂ))) = (w-(y:ℂ))^2/(2*(t:ℂ)) := by
    dsimp only [τ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr (criticalCount_pos m).ne']
  have hQi := congrArg Complex.im hQ
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] at hQi
  have hP : (finiteDysonPhase t y x w).im = ((w-(y:ℂ))^2/(2*(t:ℂ))).im+
      ∑ i, Complex.arg (w-(x i:ℂ)) := by
    have hSum : (∑ i, Complex.log (w-(x i:ℂ))).im = ∑ i, Complex.arg (w-(x i:ℂ)) := by
      change Complex.imCLM (∑ i, Complex.log (w-(x i:ℂ))) = _
      rw [map_sum]
      simp only [Complex.imCLM_apply,Complex.log_im]
    unfold finiteDysonPhase
    rw [Complex.add_im,hSum]
    push_cast
    rfl
  rw [hP]
  have hN : criticalCount m ≠ 0 := (criticalCount_pos m).ne'
  have hE := congrArg (fun v : ℝ => criticalCount m*v) he
  rw [mul_add,mul_div_cancel₀ _ hN,hQi] at hE
  linear_combination -hE

theorem stieltjesSubordination_at_dysonSaddle {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) :
    stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (dysonGraphEdge t x u v:ℂ) = stieltjesSpectralPoint u v := by
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let τ := t*criticalCount m
  have hμ : μ ≠ 0 := dysonEmpiricalLaw_ne_zero x
  have hτ : 0 < τ := mul_pos ht (criticalCount_pos m)
  have hD (i : Fin (m+1)) : 0 < dysonDistanceSq (u-x i) v := by
    unfold dysonDistanceSq
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hY := dysonGraphEdge_eq_stieltjesBoundaryCoordinate x hv.le hD hMass
  have hV : stieltjesVerticalRoot μ τ⁻¹ u = v := by
    apply stieltjesVerticalRoot_eq_of_witness hμ hv
    rw [stieltjesHeightIntegral_dysonEmpiricalLaw,hMass]
    dsimp only [τ]
    rw [mul_inv_rev,div_eq_mul_inv,mul_comm]
  have hReal : stieltjesSubordinationReal μ hμ hτ (dysonGraphEdge t x u v:ℂ) = u := by
    rw [stieltjesSubordinationReal,dif_neg (by simp),Complex.ofReal_re,← hY]
    exact (stieltjesBoundaryOrderIso μ hμ hτ).symm_apply_apply u
  change stieltjesSubordination μ hμ hτ (dysonGraphEdge t x u v:ℂ) = _
  rw [stieltjesSubordination,if_neg (by simp),hReal,stieltjesBoundaryPoint,hV]

theorem im_finiteDysonPhase_at_saddle_eq_freeConvolution_tail {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v) (hR : ∀ i, |x i| ≤ R)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m))
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im =
      Real.pi*criticalCount m*ν.real (Ioi (dysonGraphEdge t x u v)) := by
  have h := im_finiteDysonPhase_eq_semicircleConvolution_tail x ht hR (dysonGraphEdge t x u v)
  dsimp only at h
  rwa [stieltjesSubordination_at_dysonSaddle x ht hv hMass] at h

end
end AggarwalHuang
