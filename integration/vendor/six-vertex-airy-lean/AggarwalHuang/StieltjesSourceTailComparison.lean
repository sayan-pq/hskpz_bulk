import AggarwalHuang.StieltjesConvolutionTailPhase
import AggarwalHuang.StieltjesBoundaryLipschitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Comparing source tails with the semicircle-convolution tails

The boundary-phase formula has a nonnegative integrand. Every source
point to the right of the real subordination coordinate contributes at
least half of pi. This transfers the tail-growth bound back to the source.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal

noncomputable section

theorem complex_arg_correction_nonneg {z : ℂ} (hz : z ≠ 0) (hIm : 0 ≤ z.im) :
    0 ≤ Complex.arg z-z.re*z.im/Complex.normSq z := by
  have hArg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hIm
  have hTrig : z.re*z.im/Complex.normSq z=Real.sin (2*Complex.arg z)/2 := by
    rw [Real.sin_two_mul,Complex.sin_arg,Complex.cos_arg hz,← Complex.sq_norm]
    field_simp [norm_ne_zero_iff.mpr hz]
  rw [hTrig]
  have hSin := Real.sin_le (show 0 ≤ 2*Complex.arg z by linarith only [hArg])
  linarith only [hSin]

theorem pi_div_two_le_complex_arg_correction {z : ℂ} (hz : z ≠ 0)
    (hRe : z.re ≤ 0) (hIm : 0 ≤ z.im) :
    Real.pi/2 ≤ Complex.arg z-z.re*z.im/Complex.normSq z := by
  have hArg : Real.pi/2 ≤ Complex.arg z := by
    by_contra! h
    rcases Complex.arg_lt_pi_div_two_iff.mp h with h | h | h
    · exact (not_lt_of_ge hRe) h
    · exact (not_lt_of_ge hIm) h
    · exact hz h
  have hFrac : z.re*z.im/Complex.normSq z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hRe hIm) (Complex.normSq_nonneg z)
  linarith only [hArg,hFrac]

/-- At every real target, the source mass above its real subordination
coordinate is at most twice the actual convolved upper tail. -/
theorem source_tail_le_two_semicircleConvolution_tail
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ,|x| ≤ R) (y : ℝ) :
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let w := stieltjesSubordination μ hμ hτ (y:ℂ)
    μ.real (Ici w.re) ≤ 2*ν.real (Ioi y) := by
  intro ν w
  let E := stieltjesSubordinationReal μ hμ hτ (y:ℂ)
  have hW : w=stieltjesBoundaryPoint μ τ E := by
    simp only [w,stieltjesSubordination,Complex.ofReal_im,lt_self_iff_false,if_false,E]
  have hData := admissible_stieltjesBoundaryPoint μ hμ hτ E
  rw [← hW] at hData
  obtain ⟨hAvoid,hSquare,hSquareBound⟩ := hData
  have hIm : 0 ≤ w.im := by
    rw [hW,stieltjesBoundaryPoint,stieltjesSpectralPoint_im]
    exact stieltjesVerticalRoot_nonneg _ _ _
  let res := fun x : ℝ => ((x:ℂ)-w)⁻¹
  have hResMeas : Measurable res := (Complex.measurable_ofReal.sub measurable_const).inv
  have hMem : MemLp res 2 μ := (memLp_two_iff_integrable_sq_norm hResMeas.aestronglyMeasurable).mpr hSquare
  have hResI : Integrable res μ := hMem.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hResReI : Integrable (fun x => (res x).re) μ := hResI.re
  have hResIntegralRe : (∫ x,(res x).re ∂μ)=(∫ x,res x ∂μ).re := integral_re hResI
  have hArgI : Integrable (fun x : ℝ => Complex.arg (w-(x:ℂ))) μ :=
    (integrable_const Real.pi).mono'
      (Complex.measurable_arg.comp (measurable_const.sub Complex.measurable_ofReal)).aestronglyMeasurable
      (ae_of_all _ fun x => Complex.abs_arg_le_pi _)
  let F := fun x : ℝ => Complex.arg (w-(x:ℂ))+w.im*(res x).re
  have hFI : Integrable F μ := hArgI.add (hResReI.const_mul w.im)
  have hRe : w.re-y=τ*(stieltjesTransform μ w).re := by
    have h := congrArg Complex.re (stieltjesSubordination_sub_eq μ hμ hτ (z := (y:ℂ)) (by simp))
    simpa only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      zero_mul,sub_zero,semicircleSubordinationTransform,Function.comp_apply,w] using h
  have hQuad : (((w-(y:ℂ))^2)/(2*(τ:ℂ))).im=w.im*(stieltjesTransform μ w).re := by
    rw [show 2*(τ:ℂ)=((2*τ:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_im,pow_two,
      Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    apply (div_eq_iff (show 2*τ ≠ 0 by positivity)).mpr
    have hScaled := congrArg (fun r : ℝ => r*w.im) hRe
    nlinarith only [hScaled]
  have hIntegral : (∫ x,F x ∂μ)=Real.pi*ν.real (Ioi y) := by
    have hPhase := semicircleFreeConvolutionMeasure_tail_eq_boundaryPhase μ hμ hτ hR y
    change Real.pi*ν.real (Ioi y)=(∫ x,Complex.arg (w-(x:ℂ)) ∂μ)+
      (((w-(y:ℂ))^2)/(2*(τ:ℂ))).im at hPhase
    rw [hQuad] at hPhase
    rw [show (∫ x,F x ∂μ)=(∫ x,Complex.arg (w-(x:ℂ)) ∂μ)+w.im*(stieltjesTransform μ w).re by
      change (∫ x,Complex.arg (w-(x:ℂ))+w.im*(res x).re ∂μ)=_
      rw [integral_add hArgI (hResReI.const_mul w.im),integral_const_mul,hResIntegralRe]
      simp only [stieltjesTransform,stieltjesPowerIntegral,stieltjesPowerIntegrand,pow_one,res]]
    exact hPhase.symm
  have hPoint : ∀ᵐ x ∂μ,(Ici w.re).indicator (fun _ => Real.pi/2) x ≤ F x := by
    filter_upwards [hAvoid] with x hx
    have hz : w-(x:ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx))
    have hImZ : 0 ≤ (w-(x:ℂ)).im := by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hIm
    have hFEq : F x=Complex.arg (w-(x:ℂ))-
        (w-(x:ℂ)).re*(w-(x:ℂ)).im/Complex.normSq (w-(x:ℂ)) := by
      dsimp only [F,res]
      rw [show (x:ℂ)-w= -(w-(x:ℂ)) by ring,inv_neg,Complex.neg_re,Complex.inv_re]
      simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]
      ring
    rw [hFEq]
    by_cases hRange : w.re ≤ x
    · rw [indicator_of_mem (show x ∈ Ici w.re from hRange)]
      exact pi_div_two_le_complex_arg_correction hz (by simpa only [Complex.sub_re,Complex.ofReal_re] using sub_nonpos.mpr hRange) hImZ
    · rw [indicator_of_notMem (show x ∉ Ici w.re from hRange)]
      exact complex_arg_correction_nonneg hz hImZ
  have hLe := integral_mono_ae ((integrable_const (Real.pi/2)).indicator measurableSet_Ici) hFI hPoint
  rw [integral_indicator measurableSet_Ici,integral_const,smul_eq_mul,
    measureReal_restrict_apply_univ,hIntegral] at hLe
  by_contra! h
  have hPos := mul_pos Real.pi_pos (sub_pos.mpr h)
  nlinarith only [hLe,hPos]

end
end AggarwalHuang
