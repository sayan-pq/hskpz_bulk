import AggarwalHuang.StieltjesBoundaryObservationArc
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Height-weighted velocity energy on a positive boundary band

Cauchy--Schwarz bounds the quartic resolvent mass from below.  The
exact real characteristic derivative then controls the full complex
boundary velocity by its real part.  Integration gives a bound in
terms of the horizontal displacement of the actual contour.
-/

namespace AggarwalHuang

open Complex Filter Set MeasureTheory
open scoped Interval Topology

noncomputable section

theorem stieltjes_denominator_integral_sq_le_mass_mul_quartic
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im) :
    (∫ x : ℝ,(stieltjesQuadraticDenominator w x)⁻¹ ∂μ)^2 ≤
      μ.real univ*(∫ x : ℝ,((stieltjesQuadraticDenominator w x)⁻¹)^2 ∂μ) := by
  let f (x : ℝ) := (stieltjesQuadraticDenominator w x)⁻¹
  have hNonneg (x : ℝ) : 0 ≤ f x := inv_nonneg.mpr
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hMeas : Measurable f := by
    dsimp only [f,stieltjesQuadraticDenominator]
    fun_prop
  have hF : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr (by
    simpa only [Real.norm_eq_abs,sq_abs] using integrable_stieltjesQuadraticDenominator_inv_sq μ hw)
  have hOne : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ := memLp_const 1
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (by norm_num [Real.holderConjugate_iff] : (2:ℝ).HolderConjugate 2)
    (ae_of_all _ hNonneg) (ae_of_all _ (fun _ : ℝ => zero_le_one))
    (show MemLp f (ENNReal.ofReal (2:ℝ)) μ by simpa using hF)
    (show MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) μ by simpa using hOne)
  have hH : (∫ x : ℝ,f x ∂μ) ≤
      Real.sqrt (∫ x : ℝ,(f x)^2 ∂μ)*Real.sqrt (μ.real univ) := by
    simpa only [mul_one,Real.rpow_two,Real.one_rpow,one_pow,integral_const,smul_eq_mul,mul_one,
      Real.sqrt_eq_rpow,one_div] using hHolder
  have hSq := mul_self_le_mul_self (integral_nonneg hNonneg) hH
  rw [← pow_two,← pow_two,mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (measureReal_nonneg)] at hSq
  simpa only [f,mul_comm] using hSq

theorem stieltjesBoundaryObservation_velocity_height_energy_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {q : ℝ} (hq : 0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    let w := stieltjesBoundaryObservationPath μ hμ hτ q
    let d := stieltjesBoundaryObservationVelocity μ hμ hτ q
    2*w.im^2*‖d‖^2 ≤ τ*μ.real univ*d.re := by
  intro w d
  let J := ∫ x : ℝ,((stieltjesQuadraticDenominator w x)⁻¹)^2 ∂μ
  have hReal : (stieltjesCharacteristic μ τ w).im = 0 := by
    change (stieltjesCharacteristic μ τ (stieltjesSubordination μ hμ hτ (q:ℂ))).im = 0
    rw [stieltjesCharacteristic_subordination_eq μ hμ hτ (by simp),Complex.ofReal_im]
  have hMass := stieltjes_integral_inv_denominator_eq_of_real_characteristic μ hq hτ hReal
  have hSq := stieltjes_denominator_integral_sq_le_mass_mul_quartic μ hq
  rw [hMass] at hSq
  have hBudget : 1 ≤ τ^2*μ.real univ*J := by
    have h := mul_le_mul_of_nonneg_left hSq (sq_nonneg τ)
    have hInv : τ^2*(τ⁻¹)^2=1 := by field_simp
    dsimp only [J]
    nlinarith only [h,hInv]
  have hIdentity : (2*τ*w.im^2*J)*‖d‖^2 = d.re := by
    rw [← re_one_sub_stieltjesInverseSquareIntegral μ hq hτ hMass]
    dsimp only [d,stieltjesBoundaryObservationVelocity]
    rw [norm_inv,inv_pow,Complex.inv_re,Complex.normSq_eq_norm_sq,div_eq_mul_inv]
  calc
    _ = 1*(2*w.im^2*‖d‖^2) := by ring
    _ ≤ (τ^2*μ.real univ*J)*(2*w.im^2*‖d‖^2) :=
      mul_le_mul_of_nonneg_right hBudget (by positivity)
    _ = _ := by rw [← hIdentity]; ring

theorem integral_stieltjesBoundaryObservation_height_energy_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {a b : ℝ} (hab : a ≤ b)
    (hPos : ∀ q ∈ Icc a b,0 < (stieltjesBoundaryObservationPath μ hμ hτ q).im) :
    let W := stieltjesBoundaryObservationPath μ hμ hτ
    let d := stieltjesBoundaryObservationVelocity μ hμ hτ
    (∫ q in a..b,2*(W q).im^2*‖d q‖^2) ≤
      τ*μ.real univ*((W b).re-(W a).re) := by
  intro W d
  have hWC : Continuous W := continuous_stieltjesBoundaryObservationPath μ hμ hτ
  have hDC : ContinuousOn d (Icc a b) := fun q hq =>
    (continuousAt_stieltjesBoundaryObservationVelocity μ hμ hτ (hPos q hq)).continuousWithinAt
  have hFC : ContinuousOn (fun q => 2*(W q).im^2*‖d q‖^2) (Icc a b) :=
    (continuousOn_const.mul ((Complex.continuous_im.comp hWC).continuousOn.pow 2)).mul (hDC.norm.pow 2)
  have hGC : ContinuousOn (fun q => τ*μ.real univ*(d q).re) (Icc a b) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hDC)
  have hFTC : (∫ q in a..b,(d q).re) = (W b).re-(W a).re :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (Complex.continuous_re.comp hWC).continuousOn
      (fun q hq => Complex.reCLM.hasFDerivAt.comp_hasDerivAt q
        (hasDerivAt_stieltjesBoundaryObservationPath μ hμ hτ (hPos q ⟨hq.1.le,hq.2.le⟩)))
      ((Complex.continuous_re.comp_continuousOn hDC).intervalIntegrable_of_Icc hab)
  have h := intervalIntegral.integral_mono_on (μ := volume) hab
    (hFC.intervalIntegrable_of_Icc hab) (hGC.intervalIntegrable_of_Icc hab)
    (fun q hq => stieltjesBoundaryObservation_velocity_height_energy_le μ hμ hτ (hPos q hq))
  rw [intervalIntegral.integral_const_mul,hFTC] at h
  exact h

end
end AggarwalHuang
