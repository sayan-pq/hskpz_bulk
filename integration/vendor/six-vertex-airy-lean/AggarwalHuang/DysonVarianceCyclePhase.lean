import AggarwalHuang.DysonSeparatedPhaseKernel

/-!
# Exact observation cancellation in the deformed variance cycle

Multiplying the two reversed kernels cancels the observation quadratics.
Both physical half-line integrations therefore reduce to separated
complex Laplace factors at one common threshold phase.
-/

namespace AggarwalHuang

open Complex

noncomputable section

theorem finiteDysonPhase_reverse_cycle_observation_shift {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (s y z : ℝ) (w₁ z₁ w₂ z₂ : ℂ) :
    finiteDysonPhase t y x w₁-finiteDysonPhase t z x z₁+
      finiteDysonPhase t z x w₂-finiteDysonPhase t y x z₂=
    finiteDysonPhase t s x w₁-finiteDysonPhase t s x z₁+
      finiteDysonPhase t s x w₂-finiteDysonPhase t s x z₂-
      ((y-s:ℝ):ℂ)*(w₁-z₂)/(t:ℂ)-((z-s:ℝ):ℂ)*(w₂-z₁)/(t:ℂ) := by
  unfold finiteDysonPhase
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  ring

theorem exp_finiteDysonPhase_reverse_cycle_observation_shift {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (s y z : ℝ) (w₁ z₁ w₂ z₂ : ℂ) :
    Complex.exp (finiteDysonPhase t y x w₁-finiteDysonPhase t z x z₁)*
      Complex.exp (finiteDysonPhase t z x w₂-finiteDysonPhase t y x z₂)=
    Complex.exp (finiteDysonPhase t s x w₁-finiteDysonPhase t s x z₁+
      finiteDysonPhase t s x w₂-finiteDysonPhase t s x z₂)*
      Complex.exp (-((y-s:ℝ):ℂ)*(w₁-z₂)/(t:ℂ)-((z-s:ℝ):ℂ)*(w₂-z₁)/(t:ℂ)) := by
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 1
  have h := finiteDysonPhase_reverse_cycle_observation_shift x ht s y z w₁ z₁ w₂ z₂
  linear_combination h

end
end AggarwalHuang
