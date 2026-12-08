import AggarwalHuang.StieltjesArgBoundary

/-!
# The free-convolution tail as the boundary phase of its subordination point
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

/-- A phase formula for the actual semicircle-convolution tail. It applies across every
spectral band and gap, with no connected-support assumption. -/
theorem semicircleFreeConvolutionMeasure_tail_eq_boundaryPhase
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (y : ℝ) :
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let w := stieltjesSubordination μ hμ hτ (y:ℂ)
    Real.pi*ν.real (Ioi y) =
      (∫ x : ℝ, Complex.arg (w-(x:ℂ)) ∂μ)+
        ((w-(y:ℂ))^2/(2*(τ:ℂ))).im := by
  intro ν w
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  letI : NullSingletonClass ν := inferInstanceAs
    (NullSingletonClass (volume.withDensity (fun x => ENNReal.ofReal (semicircleConvolutionDensity μ hμ hτ x))))
  obtain ⟨S,hS⟩ := ae_supportBound_semicircleFreeConvolutionMeasure μ hμ hτ hR
  let Z (η : ℝ) := stieltjesSpectralPoint y η
  let W (η : ℝ) := stieltjesSubordination μ hμ hτ (Z η)
  have hZ : Tendsto Z (𝓝[>] 0) (𝓝 (y:ℂ)) := by
    have hC : Continuous Z := by unfold Z stieltjesSpectralPoint; fun_prop
    rw [← show Z 0 = (y:ℂ) by simp [Z,stieltjesSpectralPoint]]
    exact (hC.continuousAt (x := 0)).continuousWithinAt
  have hW : Tendsto W (𝓝[>] 0) (𝓝 w) :=
    (continuous_stieltjesSubordination μ hμ hτ).continuousAt.tendsto.comp hZ
  have hPos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 ≤ (W η).im := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (stieltjesSubordination_im_pos μ hμ hτ (by simpa only [Z,stieltjesSpectralPoint_im] using (show 0 < η from hη))).le
  have hAvoid : ∀ᵐ x : ℝ ∂μ, w-(x:ℂ) ≠ 0 := by
    obtain ⟨hA,_,_⟩ := admissible_stieltjesClosedPoint μ hμ hτ
      (stieltjesSubordinationReal μ hμ hτ (y:ℂ)) (y:ℂ).im
    rw [← stieltjesSubordination_eq_closedPoint μ hμ hτ (y:ℂ)] at hA
    exact hA.mono fun _ hx => sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx))
  have hArg := tendsto_integral_arg_of_upperApproach μ W hW hPos hAvoid
  have hQ : Tendsto (fun η : ℝ => (((W η-Z η)^2)/(2*(τ:ℂ))).im) (𝓝[>] 0)
      (𝓝 (((w-(y:ℂ))^2)/(2*(τ:ℂ))).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (((hW.sub hZ).pow 2).div_const _)
  have hL := tendsto_stieltjesLogPotential_im_to_tail ν hS y
  have hRhs := hArg.add hQ
  have hEq : (fun η : ℝ => (stieltjesLogPotential ν (Z η)).im) =ᶠ[𝓝[>] 0]
      (fun η : ℝ => (∫ x : ℝ, Complex.arg (W η-(x:ℂ)) ∂μ)+(((W η-Z η)^2)/(2*(τ:ℂ))).im) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hP : 0 < (Z η).im := by simpa only [Z,stieltjesSpectralPoint_im] using (show 0 < η from hη)
    have hZero := im_semicircleLogPotentialDifference_eq_zero μ hμ hτ hR hP
    have hInt := integral_im (integrable_stieltjesLogKernel μ hR (stieltjesSubordination_im_pos μ hμ hτ hP))
    change (∫ x : ℝ, (Complex.log (W η-(x:ℂ))).im ∂μ) =
      (stieltjesLogPotential μ (W η)).im at hInt
    simp only [Complex.log_im] at hInt
    have hQuad : (τ:ℂ)/2*(semicircleSubordinationTransform μ hμ hτ (Z η))^2 =
        (W η-Z η)^2/(2*(τ:ℂ)) := by
      rw [stieltjesSubordination_sub_eq μ hμ hτ hP.le]
      field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']
    change (stieltjesLogPotential ν (Z η)).im-(stieltjesLogPotential μ (W η)).im-
      ((τ:ℂ)/2*(semicircleSubordinationTransform μ hμ hτ (Z η))^2).im = 0 at hZero
    rw [hQuad,← hInt] at hZero
    linarith only [hZero]
  exact tendsto_nhds_unique (hL.congr' hEq) hRhs

end
end AggarwalHuang
