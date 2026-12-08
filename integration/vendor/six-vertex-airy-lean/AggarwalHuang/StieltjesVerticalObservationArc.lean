import AggarwalHuang.StieltjesCharacteristicPositiveBoundary
import AggarwalHuang.DysonObservationDescent
import AggarwalHuang.DysonTiltedEnclosingContour

/-!
# Native vertical observation arcs

The actual subordination image of a vertical observation segment is
a native contour arc.  A positive initial boundary height supplies
strict characteristic stability at the initial endpoint; interior
stability follows from the strict resolvent-square bound.
-/

namespace AggarwalHuang

open Complex Filter Set MeasureTheory
open scoped Topology

noncomputable section

def stieltjesVerticalObservationPath
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) (q : ℝ) : ℂ :=
  stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint E q)

def stieltjesVerticalObservationVelocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) (q : ℝ) : ℂ :=
  I*(1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
    (stieltjesVerticalObservationPath μ hμ hτ E q))⁻¹

theorem continuous_stieltjesVerticalObservationPath
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) : Continuous (stieltjesVerticalObservationPath μ hμ hτ E) := by
  apply (continuous_stieltjesSubordination μ hμ hτ).comp
  change Continuous (fun q : ℝ => (E:ℂ)+(q:ℂ)*I)
  fun_prop

theorem stieltjesVerticalObservationPath_im_pos
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) (hPos : 0 < (stieltjesSubordination μ hμ hτ (E:ℂ)).im)
    {q : ℝ} (hq : 0 ≤ q) : 0 < (stieltjesVerticalObservationPath μ hμ hτ E q).im := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · simpa only [stieltjesVerticalObservationPath,stieltjesSpectralPoint,
      Complex.ofReal_zero,zero_mul,add_zero] using hPos
  · exact stieltjesSubordination_im_pos μ hμ hτ (by simpa using hq)

theorem stieltjesVerticalObservation_denominator_ne_zero
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) (hPos : 0 < (stieltjesSubordination μ hμ hτ (E:ℂ)).im)
    {q : ℝ} (hq : 0 ≤ q) :
    1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
      (stieltjesVerticalObservationPath μ hμ hτ E q) ≠ 0 := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · simpa only [stieltjesVerticalObservationPath,stieltjesSpectralPoint,
      Complex.ofReal_zero,zero_mul,add_zero] using
      stieltjesSubordination_boundary_derivative_denominator_ne_zero μ hμ hτ E hPos
  · have hNorm := norm_tau_stieltjesInverseSquareIntegral_subordination_lt_one μ hμ hτ
      (z := stieltjesSpectralPoint E q) (by simpa using hq)
    intro hZero
    have hEq := sub_eq_zero.mp hZero
    change 1=(τ:ℂ)*stieltjesInverseSquareIntegral μ
      (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint E q)) at hEq
    rw [← hEq,norm_one] at hNorm
    exact (lt_irrefl 1 hNorm)

theorem continuousAt_stieltjesVerticalObservationVelocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) (hPos : 0 < (stieltjesSubordination μ hμ hτ (E:ℂ)).im)
    {q : ℝ} (hq : 0 ≤ q) :
    ContinuousAt (stieltjesVerticalObservationVelocity μ hμ hτ E) q := by
  have hPath : ContinuousAt (stieltjesVerticalObservationPath μ hμ hτ E) q :=
    (continuous_stieltjesVerticalObservationPath μ hμ hτ E).continuousAt
  have hM := (continuousAt_stieltjesInverseSquareIntegral μ
    (stieltjesVerticalObservationPath_im_pos μ hμ hτ E hPos hq)).comp hPath
  exact continuousAt_const.mul ((continuousAt_const.sub (continuousAt_const.mul hM)).inv₀
    (stieltjesVerticalObservation_denominator_ne_zero μ hμ hτ E hPos hq))

theorem hasDerivAt_stieltjesVerticalObservationPath
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (stieltjesVerticalObservationPath μ hμ hτ E)
      (stieltjesVerticalObservationVelocity μ hμ hτ E q) q :=
  hasDerivAt_stieltjesSubordination_vertical μ hμ hτ hq E

/-- The actual subordination image of the vertical segment from `E`
to `E+B*I`, with its exact inverse-characteristic velocity. -/
def stieltjesVerticalObservationArc
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) (hPos : 0 < (stieltjesSubordination μ hμ hτ (E:ℂ)).im)
    {B : ℝ} (hB : 0 ≤ B) : DysonContourArc 0 B where
  path := stieltjesVerticalObservationPath μ hμ hτ E
  velocity := stieltjesVerticalObservationVelocity μ hμ hτ E
  continuousOn_path := (continuous_stieltjesVerticalObservationPath μ hμ hτ E).continuousOn
  hasDerivWithinAt_path := fun _q hq =>
    (hasDerivAt_stieltjesVerticalObservationPath μ hμ hτ E hq.1).hasDerivWithinAt
  intervalIntegrable_velocity := ContinuousOn.intervalIntegrable_of_Icc hB
    (fun _ hq => (continuousAt_stieltjesVerticalObservationVelocity μ hμ hτ E hPos hq.1).continuousWithinAt)

@[simp] theorem stieltjesVerticalObservationArc_path
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) (hPos : 0 < (stieltjesSubordination μ hμ hτ (E:ℂ)).im)
    {B : ℝ} (hB : 0 ≤ B) (q : ℝ) :
    (stieltjesVerticalObservationArc μ hμ hτ E hPos hB).path q =
      stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint E q) := rfl

@[simp] theorem stieltjesVerticalObservationArc_velocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) (hPos : 0 < (stieltjesSubordination μ hμ hτ (E:ℂ)).im)
    {B : ℝ} (hB : 0 ≤ B) (q : ℝ) :
    (stieltjesVerticalObservationArc μ hμ hτ E hPos hB).velocity q =
      I*(1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
        (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint E q)))⁻¹ := rfl

end
end AggarwalHuang
