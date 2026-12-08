import AggarwalHuang.DysonMixedResidueSecondNativeKernel
import AggarwalHuang.SignedPoleGaussianAssembly

/-! # Signed mixed-strip bounds apply to the original residue kernel in both native orders -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_mixed_residue_first_native_integrable_signed_bound {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (X V Z W : ℝ → ℂ) (left : Bool)
    (μ : Measure (ℝ × ℝ))
    (hGeometry : ∀ e,∀ᵐ p ∂μ,(Z p.2).re < cR ∧ (X p.1).re < cR ∧
      cL < (Z p.2).re ∧ cL < (X p.1).re ∧ (∀ i,Z p.2 ≠ (x i:ℂ)) ∧
      (∀ i,poleStripReflection e (X p.1) ≠ (x i:ℂ)) ∧
      ((GA.path (Z p.2).im).re < (Z p.2).re ↔ left=false) ∧
      ((GB.path (Z p.2).im).re < (Z p.2).re ↔ left=false)) {BP BG₀ BG₁ : ℝ} :
    let δ := (a-b)/t
    let c := fun r => (if left then verticalGraphCutValue GA (X r) else 1-verticalGraphCutValue GB (X r))*V r
    let τ := fun p : ℝ × ℝ => verticalGraphCutValue GA (X p.1)*(1-verticalGraphCutValue GB (X p.1))
    let Pole := fun e => if left then selectedPoleProductKernel 0 1 X Z W c e else
      selectedPoleProductKernel δ 1 X Z W c e
    let Gaussian := fun e => gaussianCoreReflectedPoleProduct
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b) X V Z W τ e
    (∀ e,Integrable (Pole e) μ) → (∀ e,Integrable (Gaussian e) μ) →
    |(∫ p,Pole false p-Pole true p ∂μ).re| ≤ BP →
    (∫ p,‖Gaussian false p‖ ∂μ) ≤ BG₀ → (∫ p,‖Gaussian true p‖ ∂μ) ≤ BG₁ →
    (∀ e,Integrable (dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL X V Z W e) μ) ∧
      |(∫ p,dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL X V Z W false p-
        dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL X V Z W true p ∂μ).re| ≤ BP+BG₀+BG₁ := by
  intro δ c τ Pole Gaussian hP hG hBP hBG₀ hBG₁
  apply signed_pole_gaussian_assembly μ
    (fun e => dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL X V Z W e) Pole Gaussian ?_ hP hG hBP hBG₀ hBG₁
  intro e
  filter_upwards [hGeometry e] with p hp
  obtain ⟨hRZ,hRX,hLZ,hLX,hNZ,hNX,hGa,hGb⟩ := hp
  simpa only [Pole,Gaussian,ite_apply] using dyson_mixed_residue_first_native_kernel_eq x GA GB hEvenA hEvenB ht a b cR cL
    X V Z W left e p hRZ hRX hLZ hLX hNZ hNX hGa hGb

theorem dyson_mixed_residue_second_native_integrable_signed_bound {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (X V Z W : ℝ → ℂ) (left : Bool)
    (μ : Measure (ℝ × ℝ))
    (hGeometry : ∀ e,∀ᵐ p ∂μ,(Z p.2).re < cR ∧ (X p.1).re < cR ∧
      cL < (Z p.2).re ∧ cL < (X p.1).re ∧ (∀ i,Z p.2 ≠ (x i:ℂ)) ∧
      (∀ i,poleStripReflection e (X p.1) ≠ (x i:ℂ)) ∧
      ((GA.path (Z p.2).im).re < (Z p.2).re ↔ left=false) ∧
      ((GB.path (Z p.2).im).re < (Z p.2).re ↔ left=false)) {BP BG₀ BG₁ : ℝ} :
    let δ := (a-b)/t
    let c := fun r => (if left then verticalGraphCutValue GA (X r) else 1-verticalGraphCutValue GB (X r))*V r
    let τ := fun p : ℝ × ℝ => verticalGraphCutValue GA (X p.1)*(1-verticalGraphCutValue GB (X p.1))
    let Pole := fun e => if left then selectedPoleProductKernel δ (-1) X Z W c e else
      selectedPoleProductKernel 0 1 X Z W c e
    let Gaussian := fun e => gaussianCoreReflectedPoleProduct
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a) X V Z W τ e
    (∀ e,Integrable (Pole e) μ) → (∀ e,Integrable (Gaussian e) μ) →
    |(∫ p,Pole false p-Pole true p ∂μ).re| ≤ BP →
    (∫ p,‖Gaussian false p‖ ∂μ) ≤ BG₀ → (∫ p,‖Gaussian true p‖ ∂μ) ≤ BG₁ →
    (∀ e,Integrable (dysonMixedResidueSecondNativeKernel x GA GB t a b cR cL X V Z W e) μ) ∧
      |(∫ p,dysonMixedResidueSecondNativeKernel x GA GB t a b cR cL X V Z W false p-
        dysonMixedResidueSecondNativeKernel x GA GB t a b cR cL X V Z W true p ∂μ).re| ≤ BP+BG₀+BG₁ := by
  intro δ c τ Pole Gaussian hP hG hBP hBG₀ hBG₁
  apply signed_pole_gaussian_assembly μ
    (fun e => dysonMixedResidueSecondNativeKernel x GA GB t a b cR cL X V Z W e) Pole Gaussian ?_ hP hG hBP hBG₀ hBG₁
  intro e
  filter_upwards [hGeometry e] with p hp
  obtain ⟨hRZ,hRX,hLZ,hLX,hNZ,hNX,hGa,hGb⟩ := hp
  simpa only [Pole,Gaussian,ite_apply] using dyson_mixed_residue_second_native_kernel_eq x GA GB hEvenA hEvenB ht a b cR cL
    X V Z W left e p hRZ hRX hLZ hLX hNZ hNX hGa hGb

end
end AggarwalHuang
