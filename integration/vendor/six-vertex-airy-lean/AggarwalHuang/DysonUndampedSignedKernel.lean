import AggarwalHuang.DysonUndampedGraphResidueFarIntegral
import AggarwalHuang.RationalArmLogCutReflection

/-! # Independently reflected principal endpoint phase kernels -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

def dysonUndampedSignedGraphResiduePointKernel {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (e f : Bool) (z₀ w v : ℂ) : ℂ :=
  let sw := dysonConjugateIf e w
  let sv := dysonConjugateIf f v
  dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w)⁻¹)*
    dysonConjugateIf f ((deriv (finiteDysonPhase t a x) v)⁻¹)*
    Complex.exp (finiteDysonPhase t a x sw-finiteDysonPhase t a x sv)*
    rationalArmLogCut sw sv z₀/(sw-sv)^2

def dysonUndampedSignedGraphResiduePhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s z₀ : ℂ) (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  dysonUndampedSignedGraphResiduePointKernel x t a e f z₀
    (positiveCurveExtension W s p.1) (positiveCurveExtension Z s p.2)

theorem dysonUndampedSignedGraphResiduePhaseKernel_false_false {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s z₀ : ℂ) :
    dysonUndampedSignedGraphResiduePhaseKernel x t a W Z s z₀ false false=
      dysonUndampedGraphResiduePhaseKernel x t a W Z s z₀ := rfl

theorem measurable_dysonUndampedSignedGraphResiduePhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s z₀ : ℂ) (e f : Bool) :
    Measurable (dysonUndampedSignedGraphResiduePhaseKernel x t a W Z s z₀ e f) := by
  have hW := measurable_positiveComplexCurveExtension W s
  have hZ := measurable_positiveComplexCurveExtension Z s
  have hD := measurable_deriv (finiteDysonPhase t a x)
  have hP := measurable_finiteDysonPhase x t a
  have hCe := (continuous_dysonConjugateIf e).measurable
  have hCf := (continuous_dysonConjugateIf f).measurable
  unfold dysonUndampedSignedGraphResiduePhaseKernel dysonUndampedSignedGraphResiduePointKernel rationalArmLogCut
  fun_prop

theorem norm_dysonUndampedSignedGraphResiduePointKernel_le {n : ℕ} (x : Fin n → ℝ)
    {t a q r B : ℝ} {w v z₀ : ℂ} (hw : 0 < w.im) (hv : 0 < v.im)
    (hD : 0 < ‖w-v‖) (hPhase : (finiteDysonPhase t a x w-finiteDysonPhase t a x v).re= -q-r)
    (hCut : ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ ≤ B) :
    ‖dysonUndampedSignedGraphResiduePointKernel x t a e f z₀ w v‖ ≤
      Real.exp (-q-r)*(‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*
        ‖(deriv (finiteDysonPhase t a x) v)⁻¹‖/‖w-v‖^2)*B := by
  have hDist := norm_sub_le_signed_sub_of_upper hw hv e f
  have hNum : 0 ≤ ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*‖(deriv (finiteDysonPhase t a x) v)⁻¹‖ := by positivity
  have hPair := div_le_div_of_nonneg_left hNum (sq_pos_of_pos hD) (pow_le_pow_left₀ (norm_nonneg _) hDist 2)
  have hRe : (finiteDysonPhase t a x (dysonConjugateIf e w)-finiteDysonPhase t a x (dysonConjugateIf f v)).re= -q-r := by
    simp only [Complex.sub_re]
    rw [re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hw e,
      re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hv f]
    exact hPhase
  have hNorm : ‖dysonUndampedSignedGraphResiduePointKernel x t a e f z₀ w v‖=
      Real.exp (-q-r)*(‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*
        ‖(deriv (finiteDysonPhase t a x) v)⁻¹‖/‖dysonConjugateIf e w-dysonConjugateIf f v‖^2)*
          ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ := by
    dsimp only [dysonUndampedSignedGraphResiduePointKernel]
    simp only [norm_div,norm_pow,norm_mul,norm_dysonConjugateIf,norm_neg,Complex.norm_exp,hRe]
    ring
  rw [hNorm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hPair (Real.exp_nonneg _)) hCut (norm_nonneg _) (by positivity)

end
end AggarwalHuang
