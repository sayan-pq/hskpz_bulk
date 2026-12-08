import AggarwalHuang.DysonExponentialCutCoreGauge
import AggarwalHuang.DysonSteepPhaseCycle

/-! # The actual damped graph--residue phase kernel and its first-order bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

def dysonDampedGraphResiduePhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ z₀ : ℂ) (p : ℝ × ℝ) : ℂ :=
  let w := positiveCurveExtension W s₁ p.1
  let v := positiveCurveExtension Z s₂ p.2
  let δ := (a-b)/t
  (-(deriv (finiteDysonPhase t a x) w)⁻¹)*(deriv (finiteDysonPhase t b x) v)⁻¹*
    Complex.exp (finiteDysonPhase t a x w-finiteDysonPhase t b x v-((δ*(a+b)/2:ℝ):ℂ))*
    exponentialArmLogCut δ w v z₀/(w-v)^2

theorem measurable_dysonDampedGraphResiduePhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ z₀ : ℂ) :
    Measurable (dysonDampedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀) := by
  have hW := measurable_positiveComplexCurveExtension W s₁
  have hZ := measurable_positiveComplexCurveExtension Z s₂
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hPa := measurable_finiteDysonPhase x t a
  have hPb := measurable_finiteDysonPhase x t b
  have hS : Differentiable ℂ exponentialLogRemainder := fun z => (hasDerivAt_exponentialLogRemainder z).differentiableAt
  have hE : Measurable exponentialLogPrimitive := Complex.measurable_log.add hS.continuous.measurable
  unfold dysonDampedGraphResiduePhaseKernel exponentialArmLogCut
  fun_prop

theorem norm_damped_phase_cut_le_unsquared_pair
    {q r δ R C : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hδ : 0 < δ) (hR : 0 < R)
    {w v z A B : ℂ} (hz : 0 ≤ z.im)
    (hW : R ≤ w.re-z.re) (hV : R ≤ v.re-z.re)
    (hGauge : Real.exp C*Real.exp (δ*z.re) ≤ 3)
    (hShift : (A-B).re=C-q-r) :
    ‖Complex.exp (A-B)*exponentialArmLogCut δ w v z/(w-v)^2‖ ≤
      (3*Real.pi/R)/‖w-v‖ := by
  by_cases hD : w=v
  · simp only [hD,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),div_zero,norm_zero,le_refl]
  have hDPos : 0 < ‖w-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hD)
  have hCut := norm_exponential_cut_weighted_by_core_gauge_le hR hδ hz hW hV hGauge
  have hExp : Real.exp (-q-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hq,hr])
  rw [norm_div,norm_pow,norm_mul,Complex.norm_exp,hShift,
    show C-q-r=C+(-q-r) by ring,Real.exp_add]
  calc
    _ = Real.exp (-q-r)*(Real.exp C*‖exponentialArmLogCut δ w v z‖)/‖w-v‖^2 := by ring
    _ ≤ (1*(3*Real.pi*‖w-v‖/R))/‖w-v‖^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hExp hCut (by positivity) (by norm_num)
    _ = _ := by field_simp

end
end AggarwalHuang
