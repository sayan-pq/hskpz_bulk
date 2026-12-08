import AggarwalHuang.StieltjesCharacteristicPositiveBoundary
import AggarwalHuang.DysonContourArcs

/-!
# Boundary observation arcs on positive-height spectral bands

The inverse characteristic theorem computes the actual derivative of
the real boundary subordination map at every positive-height point.
Intervals contained in such a band form native contour arcs, with
their exact continuous inverse-characteristic velocities.
-/

namespace AggarwalHuang

open Complex Filter Set MeasureTheory
open scoped Topology

noncomputable section

def stieltjesBoundaryObservationPath
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (q : ℝ) : ℂ := stieltjesSubordination μ hμ hτ (q:ℂ)

def stieltjesBoundaryObservationVelocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (q : ℝ) : ℂ :=
  (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (stieltjesBoundaryObservationPath μ hμ hτ q))⁻¹

theorem continuous_stieltjesBoundaryObservationPath
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (stieltjesBoundaryObservationPath μ hμ hτ) :=
  (continuous_stieltjesSubordination μ hμ hτ).comp Complex.continuous_ofReal

theorem hasDerivAt_stieltjesBoundaryObservationPath
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {q : ℝ} (hq : 0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    HasDerivAt (stieltjesBoundaryObservationPath μ hμ hτ)
      (stieltjesBoundaryObservationVelocity μ hμ hτ q) q := by
  apply hasDerivAt_inverseStieltjesCharacteristic μ τ hq
    (continuous_stieltjesBoundaryObservationPath μ hμ hτ).continuousAt
  · exact Eventually.of_forall (fun r => stieltjesCharacteristic_subordination_eq μ hμ hτ (by simp))
  · exact stieltjesSubordination_boundary_derivative_denominator_ne_zero μ hμ hτ q hq

theorem continuousAt_stieltjesBoundaryObservationVelocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {q : ℝ} (hq : 0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    ContinuousAt (stieltjesBoundaryObservationVelocity μ hμ hτ) q := by
  have hM := (continuousAt_stieltjesInverseSquareIntegral μ hq).comp
    (continuous_stieltjesBoundaryObservationPath μ hμ hτ).continuousAt
  exact (continuousAt_const.sub (continuousAt_const.mul hM)).inv₀
    (stieltjesSubordination_boundary_derivative_denominator_ne_zero μ hμ hτ q hq)

theorem half_le_re_one_sub_inv_of_norm_le_one {b : ℂ} (hb : ‖b‖ ≤ 1)
    (hNZ : (1:ℂ)-b ≠ 0) : (1/2:ℝ) ≤ ((1-b)⁻¹).re := by
  have hDen : 0 < Complex.normSq (1-b) := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hNZ)
  have hBSq : b.re^2+b.im^2 ≤ 1 := by
    have hNorm := Complex.sq_norm b
    rw [Complex.normSq_apply] at hNorm
    nlinarith only [hNorm,hb,norm_nonneg b]
  rw [Complex.inv_re]
  apply (le_div_iff₀ hDen).mpr
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,zero_sub]
  nlinarith only [hBSq]

theorem half_le_re_stieltjesBoundaryObservationVelocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {q : ℝ} (hq : 0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    (1/2:ℝ) ≤ (stieltjesBoundaryObservationVelocity μ hμ hτ q).re := by
  let w := stieltjesBoundaryObservationPath μ hμ hτ q
  have hInv : ‖stieltjesInverseSquareIntegral μ w‖ ≤
      ∫ x : ℝ,‖((x:ℂ)-w)⁻¹‖^2 ∂μ := by
    unfold stieltjesInverseSquareIntegral
    have h := norm_integral_le_integral_norm (μ := μ) (fun x : ℝ => (((x:ℂ)-w)⁻¹)^2)
    simpa only [norm_pow] using h
  have hA := (admissible_stieltjesSubordination μ hμ hτ (q:ℂ)).2.2
  have hNorm : ‖(τ:ℂ)*stieltjesInverseSquareIntegral μ w‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ.le]
    exact (mul_le_mul_of_nonneg_left hInv hτ.le).trans hA
  exact half_le_re_one_sub_inv_of_norm_le_one hNorm
    (stieltjesSubordination_boundary_derivative_denominator_ne_zero μ hμ hτ q hq)

def stieltjesBoundaryObservationArc
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {a b : ℝ} (hab : a ≤ b)
    (hPos : ∀ q ∈ Icc a b,0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    DysonContourArc a b where
  path := stieltjesBoundaryObservationPath μ hμ hτ
  velocity := stieltjesBoundaryObservationVelocity μ hμ hτ
  continuousOn_path := (continuous_stieltjesBoundaryObservationPath μ hμ hτ).continuousOn
  hasDerivWithinAt_path := fun q hq =>
    (hasDerivAt_stieltjesBoundaryObservationPath μ hμ hτ (hPos q ⟨hq.1.le,hq.2.le⟩)).hasDerivWithinAt
  intervalIntegrable_velocity := ContinuousOn.intervalIntegrable_of_Icc hab
    (fun q hq => (continuousAt_stieltjesBoundaryObservationVelocity μ hμ hτ (hPos q hq)).continuousWithinAt)

@[simp] theorem stieltjesBoundaryObservationArc_path
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {a b : ℝ} (hab : a ≤ b)
    (hPos : ∀ q ∈ Icc a b,0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) (q : ℝ) :
    (stieltjesBoundaryObservationArc μ hμ hτ hab hPos).path q =
      stieltjesSubordination μ hμ hτ (q:ℂ) := rfl

@[simp] theorem stieltjesBoundaryObservationArc_velocity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {a b : ℝ} (hab : a ≤ b)
    (hPos : ∀ q ∈ Icc a b,0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) (q : ℝ) :
    (stieltjesBoundaryObservationArc μ hμ hτ hab hPos).velocity q =
      (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτ (q:ℂ)))⁻¹ := rfl

end
end AggarwalHuang
