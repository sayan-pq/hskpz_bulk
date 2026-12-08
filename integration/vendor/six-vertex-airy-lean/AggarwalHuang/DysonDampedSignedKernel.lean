import AggarwalHuang.DampedPhaseSeparateDomination
import AggarwalHuang.ExponentialCutFarGeometryReflection
import AggarwalHuang.DysonSignedSteepPhaseCycle
import AggarwalHuang.DysonDampedGraphResidueFarPointwise

/-! # Independent reflected branches for the actual damped graph--residue kernel -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

def dysonDampedSignedGraphResiduePointKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (e f : Bool) (z₀ w v : ℂ) : ℂ :=
  let δ := (a-b)/t
  let sw := dysonConjugateIf e w
  let sv := dysonConjugateIf f v
  dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w)⁻¹)*
    dysonConjugateIf f ((deriv (finiteDysonPhase t b x) v)⁻¹)*
    Complex.exp (finiteDysonPhase t a x sw-finiteDysonPhase t b x sv-((δ*(a+b)/2:ℝ):ℂ))*
    exponentialArmLogCut δ sw sv z₀/(sw-sv)^2

def dysonDampedSignedGraphResiduePhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ z₀ : ℂ) (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  dysonDampedSignedGraphResiduePointKernel x t a b e f z₀
    (positiveCurveExtension W s₁ p.1) (positiveCurveExtension Z s₂ p.2)

theorem dysonDampedSignedGraphResiduePhaseKernel_false_false {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ z₀ : ℂ) :
    dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ false false=
      dysonDampedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ := rfl

theorem measurable_dysonDampedSignedGraphResiduePhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ z₀ : ℂ) (e f : Bool) :
    Measurable (dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ e f) := by
  have hW := measurable_positiveComplexCurveExtension W s₁
  have hZ := measurable_positiveComplexCurveExtension Z s₂
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hPa := measurable_finiteDysonPhase x t a
  have hPb := measurable_finiteDysonPhase x t b
  have hS : Differentiable ℂ exponentialLogRemainder := fun z => (hasDerivAt_exponentialLogRemainder z).differentiableAt
  have hE : Measurable exponentialLogPrimitive := Complex.measurable_log.add hS.continuous.measurable
  have hCe := (continuous_dysonConjugateIf e).measurable
  have hCf := (continuous_dysonConjugateIf f).measurable
  unfold dysonDampedSignedGraphResiduePhaseKernel dysonDampedSignedGraphResiduePointKernel exponentialArmLogCut
  fun_prop

theorem norm_sub_le_signed_sub_of_upper {w v : ℂ} (hw : 0 < w.im) (hv : 0 < v.im) (e f : Bool) :
    ‖w-v‖ ≤ ‖dysonConjugateIf e w-dysonConjugateIf f v‖ := by
  cases e <;> cases f
  · exact le_rfl
  · exact (norm_sub_lt_norm_sub_conj_of_im_pos hw hv).le
  · change ‖w-v‖ ≤ ‖conj w-v‖
    rw [←Complex.norm_conj (conj w-v),map_sub,Complex.conj_conj]
    exact (norm_sub_lt_norm_sub_conj_of_im_pos hw hv).le
  · simp only [dysonConjugateIf,if_true,←map_sub,Complex.norm_conj,le_refl]

theorem norm_dysonDampedSignedGraphResiduePointKernel_le_separate_half_quartic
    {n : ℕ} (x : Fin n → ℝ) {t a b C J C₀ q r : ℝ}
    (hC : 11 ≤ C) (hJ : 11 ≤ J) (hq : 0 < q) (hr : 0 < r)
    {w v z₀ : ℂ} (hw : 0 < w.im) (hv : 0 < v.im) (hD : 0 < ‖w-v‖)
    (hData : ExponentialCutFarGeometryData ((a-b)/t) C₀ J (J+11*(q+r)) (1+(q+r)/4) w v z₀)
    (hPhase : (finiteDysonPhase t a x w-finiteDysonPhase t b x v-((((a-b)/t)*(a+b)/2:ℝ):ℂ)).re=C₀-q-r)
    (hPair : dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius r*
      ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*‖(deriv (finiteDysonPhase t b x) v)⁻¹‖/‖w-v‖^2 ≤
      (8*C*(1+q)*(1+r))^2) (e f : Bool) :
    ‖dysonDampedSignedGraphResiduePointKernel x t a b e f z₀ w v‖ ≤
      36864*Real.exp 2*C^2*J*halfExponentialQuarticPoleWeight q*halfExponentialQuarticPoleWeight r := by
  let sw := dysonConjugateIf e w
  let sv := dysonConjugateIf f v
  let δ := (a-b)/t
  let U := finiteDysonPhase t a x sw-((δ*(a+b)/2:ℝ):ℂ)
  let V := finiteDysonPhase t b x sv
  have hPhase' : (U-V).re=C₀-q-r := by
    dsimp only [U,V]
    simp only [Complex.sub_re]
    rw [re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hw e,
      re_finiteDysonPhase_dysonConjugateIf_of_upper x t b hv f]
    convert hPhase using 1
    simp only [Complex.sub_re]
    ring
  have hDist := norm_sub_le_signed_sub_of_upper hw hv e f
  have hNum : 0 ≤ dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius r*
      ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*‖(deriv (finiteDysonPhase t b x) v)⁻¹‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (dysonBandPhaseInverseRadius_pos hq).le
      (dysonBandPhaseInverseRadius_pos hr).le) (norm_nonneg _)) (norm_nonneg _)
  have hDivide := div_le_div_of_nonneg_left hNum (sq_pos_of_pos hD)
    (pow_le_pow_left₀ (norm_nonneg _) hDist 2)
  have hSignedPair := hDivide.trans hPair
  have h := norm_damped_phase_kernel_le_separate_half_quartic hC hJ hq hr
    (g₁:=dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w)⁻¹))
    (g₂:=dysonConjugateIf f ((deriv (finiteDysonPhase t b x) v)⁻¹))
    (hData.conjugateIf e f) hPhase' (by simpa only [norm_dysonConjugateIf,norm_neg] using hSignedPair)
  have hExp : U-V=finiteDysonPhase t a x sw-finiteDysonPhase t b x sv-((δ*(a+b)/2:ℝ):ℂ) := by
    dsimp only [U,V];ring
  rw [hExp] at h
  exact h

end
end AggarwalHuang
