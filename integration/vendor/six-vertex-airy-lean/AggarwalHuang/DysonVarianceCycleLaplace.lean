import AggarwalHuang.DysonVarianceCyclePhase
import AggarwalHuang.ComplexCrossHalflineLaplace

/-!
# Exact physical half-line integration of the actual variance cycle

The reversed phase product has two separated complex Laplace factors.
Their genuine integrals produce the two cross poles of the four-contour
variance expression, with absolute integrability proved first.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def dysonVarianceCyclePhysicalIntegrand {n : ℕ} (x : Fin n → ℝ) (t : ℝ)
    (w₁ z₁ w₂ z₂ : ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (finiteDysonPhase t p.1 x w₁-finiteDysonPhase t p.2 x z₁)*
    Complex.exp (finiteDysonPhase t p.2 x w₂-finiteDysonPhase t p.1 x z₂)/
      ((w₁-z₁)*(w₂-z₂))

theorem dysonVarianceCyclePhysicalIntegrand_eq_common_phase {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) (w₁ z₁ w₂ z₂ : ℂ) (p : ℝ × ℝ) :
    dysonVarianceCyclePhysicalIntegrand x t w₁ z₁ w₂ z₂ p=
      (Complex.exp (finiteDysonPhase t s x w₁-finiteDysonPhase t s x z₁+
        finiteDysonPhase t s x w₂-finiteDysonPhase t s x z₂)/((w₁-z₁)*(w₂-z₂)))*
      Complex.exp (-((p.1-s:ℝ):ℂ)*(w₁-z₂)/(t:ℂ)-((p.2-s:ℝ):ℂ)*(w₂-z₁)/(t:ℂ)) := by
  unfold dysonVarianceCyclePhysicalIntegrand
  rw [exp_finiteDysonPhase_reverse_cycle_observation_shift x ht s p.1 p.2 w₁ z₁ w₂ z₂]
  ring

theorem integrableOn_dysonVarianceCyclePhysicalIntegrand {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) {w₁ z₁ w₂ z₂ : ℂ}
    (hA : 0 < (w₁-z₂).re) (hB : (w₂-z₁).re < 0) :
    IntegrableOn (dysonVarianceCyclePhysicalIntegrand x t w₁ z₁ w₂ z₂)
      (Ioi s ×ˢ Iic s) ((volume : Measure ℝ).prod volume) := by
  change IntegrableOn (fun p : ℝ × ℝ => dysonVarianceCyclePhysicalIntegrand x t w₁ z₁ w₂ z₂ p)
    (Ioi s ×ˢ Iic s) ((volume : Measure ℝ).prod volume)
  simp_rw [dysonVarianceCyclePhysicalIntegrand_eq_common_phase x ht s]
  exact integrableOn_const_mul_exp_cross_halfline ht s hA hB _

theorem integral_dysonVarianceCyclePhysicalIntegrand {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) {w₁ z₁ w₂ z₂ : ℂ}
    (hA : 0 < (w₁-z₂).re) (hB : (w₂-z₁).re < 0) :
    (∫ p in Ioi s ×ˢ Iic s,dysonVarianceCyclePhysicalIntegrand x t w₁ z₁ w₂ z₂ p
      ∂((volume : Measure ℝ).prod volume))=
      -(t:ℂ)^2*Complex.exp (finiteDysonPhase t s x w₁-finiteDysonPhase t s x z₁+
        finiteDysonPhase t s x w₂-finiteDysonPhase t s x z₂)/
        ((w₁-z₁)*(w₂-z₂)*(w₁-z₂)*(w₂-z₁)) := by
  simp_rw [dysonVarianceCyclePhysicalIntegrand_eq_common_phase x ht s]
  rw [integral_const_mul_exp_cross_halfline ht s hA hB]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end AggarwalHuang
