import AggarwalHuang.StieltjesCharacteristicPositiveBoundary
import AggarwalHuang.DysonTiltedEnclosingContour

/-!
# Native horizontal observation arcs at positive height

At a strictly positive spectral height the actual subordination map
is holomorphic, and its derivative denominator is everywhere nonzero.
The image of any finite horizontal segment therefore has continuous,
integrable inverse-characteristic velocity.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def stieltjesHorizontalObservationPath
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (η q : ℝ) : ℂ :=
  stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint q η)

def stieltjesHorizontalObservationVelocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (η q : ℝ) : ℂ :=
  (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
    (stieltjesHorizontalObservationPath μ hμ hτ η q))⁻¹

theorem continuous_stieltjesHorizontalObservationPath
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (η : ℝ) : Continuous (stieltjesHorizontalObservationPath μ hμ hτ η) := by
  apply (continuous_stieltjesSubordination μ hμ hτ).comp
  change Continuous (fun q : ℝ => (q:ℂ)+(η:ℂ)*I)
  fun_prop

theorem stieltjesHorizontalObservationPath_im_pos
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (q : ℝ) :
    0 < (stieltjesHorizontalObservationPath μ hμ hτ η q).im :=
  stieltjesSubordination_im_pos μ hμ hτ (by simpa using hη)

theorem stieltjesHorizontalObservation_denominator_ne_zero
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (q : ℝ) :
    1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
      (stieltjesHorizontalObservationPath μ hμ hτ η q) ≠ 0 := by
  have hNorm := norm_tau_stieltjesInverseSquareIntegral_subordination_lt_one μ hμ hτ
    (z := stieltjesSpectralPoint q η) (by simpa using hη)
  intro hZero
  have hEq := sub_eq_zero.mp hZero
  change 1=(τ:ℂ)*stieltjesInverseSquareIntegral μ
    (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint q η)) at hEq
  rw [← hEq,norm_one] at hNorm
  exact (lt_irrefl 1 hNorm)

theorem continuous_stieltjesHorizontalObservationVelocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) :
    Continuous (stieltjesHorizontalObservationVelocity μ hμ hτ η) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have hPath : ContinuousAt (stieltjesHorizontalObservationPath μ hμ hτ η) q :=
    (continuous_stieltjesHorizontalObservationPath μ hμ hτ η).continuousAt
  have hM := (continuousAt_stieltjesInverseSquareIntegral μ
    (stieltjesHorizontalObservationPath_im_pos μ hμ hτ hη q)).comp hPath
  exact (continuousAt_const.sub (continuousAt_const.mul hM)).inv₀
    (stieltjesHorizontalObservation_denominator_ne_zero μ hμ hτ hη q)

theorem hasDerivAt_stieltjesHorizontalObservationPath
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (q : ℝ) :
    HasDerivAt (stieltjesHorizontalObservationPath μ hμ hτ η)
      (stieltjesHorizontalObservationVelocity μ hμ hτ η q) q :=
  hasDerivAt_stieltjesSubordination_horizontal μ hμ hτ hη q

theorem half_le_re_stieltjesHorizontalObservationVelocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (q : ℝ) :
    (1/2:ℝ) ≤ (stieltjesHorizontalObservationVelocity μ hμ hτ η q).re :=
  half_le_re_stieltjesSubordination_derivative μ hμ hτ hη q

/-- The actual subordination image of a horizontal observation
segment at a strictly positive spectral height. -/
def stieltjesHorizontalObservationArc
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) {a b : ℝ} (hab : a ≤ b) : DysonContourArc a b where
  path := stieltjesHorizontalObservationPath μ hμ hτ η
  velocity := stieltjesHorizontalObservationVelocity μ hμ hτ η
  continuousOn_path := (continuous_stieltjesHorizontalObservationPath μ hμ hτ η).continuousOn
  hasDerivWithinAt_path := fun q _ =>
    (hasDerivAt_stieltjesHorizontalObservationPath μ hμ hτ hη q).hasDerivWithinAt
  intervalIntegrable_velocity :=
    (continuous_stieltjesHorizontalObservationVelocity μ hμ hτ hη).continuousOn.intervalIntegrable_of_Icc hab

@[simp] theorem stieltjesHorizontalObservationArc_path
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) {a b : ℝ} (hab : a ≤ b) (q : ℝ) :
    (stieltjesHorizontalObservationArc μ hμ hτ hη hab).path q =
      stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint q η) := rfl

@[simp] theorem stieltjesHorizontalObservationArc_velocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) {a b : ℝ} (hab : a ≤ b) (q : ℝ) :
    (stieltjesHorizontalObservationArc μ hμ hτ hη hab).velocity q =
      (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
        (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint q η)))⁻¹ := rfl

end
end AggarwalHuang
