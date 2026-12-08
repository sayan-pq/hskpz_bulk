import AggarwalHuang.SmallSupportDysonTwoSaddleNonlocalKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The measurable normalized two-saddle graph kernel
-/

namespace AggarwalHuang

open Complex MeasureTheory

noncomputable section

def dysonTwoSaddleGraphKernelRemainder {n : ℕ} (t u₁ v₁ u₂ v₂ : ℝ)
    (x : Fin n → ℝ) (μ : Measure ℝ) (z : ℂ) : ℂ :=
  (t:ℂ)⁻¹*∫ a : ℝ, dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x a z ∂μ

theorem measurable_dysonTwoSaddleGraphKernelIntegrand {n : ℕ} (t u₁ v₁ u₂ v₂ : ℝ)
    (x : Fin n → ℝ) :
    Measurable (fun p : ℂ×ℝ => dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x p.2 p.1) := by
  let γ := dysonPairDescentGraph u₁ v₁
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let s₁ := (u₁:ℂ)+(v₁:ℂ)*I
  let s₂ := (u₂:ℂ)+(v₂:ℂ)*I
  have hVel : Measurable γ.velocity :=
    (Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I
  have hPath : Measurable (fun p : ℂ×ℝ => γ.path p.2) := γ.continuous_path.measurable.comp measurable_snd
  have hY : Measurable (fun z : ℂ => finiteDysonPhase t y₁ x z) := by unfold finiteDysonPhase; fun_prop
  have hZ : Measurable (fun z : ℂ => finiteDysonPhase t y₂ x z) := by unfold finiteDysonPhase; fun_prop
  have hPhase : Measurable (fun p : ℂ×ℝ => Complex.exp
      ((finiteDysonPhase t y₁ x (γ.path p.2)-finiteDysonPhase t y₁ x s₁)-
        (finiteDysonPhase t y₂ x p.1-finiteDysonPhase t y₂ x s₂))) :=
    Complex.continuous_exp.measurable.comp
      (((hY.comp hPath).sub_const _).sub ((hZ.comp measurable_fst).sub_const _))
  exact ((hVel.comp measurable_snd).mul hPhase).div (hPath.sub measurable_fst)

theorem measurable_dysonTwoSaddleGraphKernelRemainder {n : ℕ} (t u₁ v₁ u₂ v₂ : ℝ)
    (x : Fin n → ℝ) (μ : Measure ℝ) [SFinite μ] :
    Measurable (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x μ) := by
  have hI : StronglyMeasurable (fun z : ℂ =>
      ∫ a : ℝ, dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x a z ∂μ) :=
    (measurable_dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x).stronglyMeasurable.integral_prod_right'
  exact measurable_const.mul hI.measurable

end
end AggarwalHuang
