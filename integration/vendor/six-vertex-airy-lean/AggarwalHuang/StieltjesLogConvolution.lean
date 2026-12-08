import AggarwalHuang.StieltjesLogPotential
import AggarwalHuang.StieltjesConvolutionMass
import Mathlib.Analysis.Complex.Convex

/-!
# The logarithmic potential identity under semicircle subordination
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def semicircleLogPotentialDifference
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (z : ℂ) : ℂ :=
  stieltjesLogPotential (semicircleFreeConvolutionMeasure μ hμ hτ) z -
    stieltjesLogPotential μ (stieltjesSubordination μ hμ hτ z) -
    (τ:ℂ)/2*(semicircleSubordinationTransform μ hμ hτ z)^2

theorem hasDerivAt_semicircleLogPotentialDifference
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (semicircleLogPotentialDifference μ hμ hτ) 0 z := by
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  obtain ⟨S,hS⟩ := ae_supportBound_semicircleFreeConvolutionMeasure μ hμ hτ hR
  let w := stieltjesSubordination μ hμ hτ z
  let a := (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w)⁻¹
  let m := semicircleSubordinationTransform μ hμ hτ z
  have hw := stieltjesSubordination_im_pos μ hμ hτ hz
  have hW : HasDerivAt (stieltjesSubordination μ hμ hτ) a z := hasDerivAt_stieltjesSubordination μ hμ hτ hz
  have hN := hasDerivAt_stieltjesLogPotential ν hS hz
  have hμLog := (hasDerivAt_stieltjesLogPotential μ hR hw).comp z hW
  have hM := (hasDerivAt_stieltjesPowerIntegral μ 0 hw).comp z hW
  have hM' : HasDerivAt (semicircleSubordinationTransform μ hμ hτ)
      (stieltjesInverseSquareIntegral μ w*a) z := by
    simpa only [semicircleSubordinationTransform, stieltjesTransform, stieltjesInverseSquareIntegral,
      stieltjesPowerIntegral, stieltjesPowerIntegrand, Function.comp_def, w, Nat.cast_zero, zero_add, Nat.cast_one, one_mul] using! hM
  have hComp := (hasDerivAt_stieltjesCharacteristic μ τ hw).comp z hW
  have hEq : (stieltjesCharacteristic μ τ ∘ stieltjesSubordination μ hμ hτ) =ᶠ[𝓝 z] id := by
    have hPos : ∀ᶠ ζ : ℂ in 𝓝 z, 0 < ζ.im :=
      Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hz)
    exact hPos.mono fun ζ hζ => stieltjesCharacteristic_subordination_eq μ hμ hτ hζ.le
  have hRel : (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w)*a = 1 :=
    (hComp.congr_of_eventuallyEq hEq.symm).unique (hasDerivAt_id z)
  rw [stieltjesTransform_semicircleFreeConvolutionMeasure_eq μ hμ hτ hR hz] at hN
  have hAll := (hN.sub hμLog).sub ((hM'.pow 2).const_mul ((τ:ℂ)/2))
  convert hAll using 1
  · rfl
  · simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat]
    change 0 = -m-(-m*a)-((τ:ℂ)/2)*((2:ℂ)*m*(stieltjesInverseSquareIntegral μ w*a))
    linear_combination -m*hRel

theorem semicircleLogPotentialDifference_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    semicircleLogPotentialDifference μ hμ hτ z = semicircleLogPotentialDifference μ hμ hτ w := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hc := (convex_halfSpace_im_gt 0).isPreconnected
  exact ho.is_const_of_deriv_eq_zero hc
    (fun z hz => (hasDerivAt_semicircleLogPotentialDifference μ hμ hτ hR hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hasDerivAt_semicircleLogPotentialDifference μ hμ hτ hR hz).deriv) hz hw

end
end AggarwalHuang
