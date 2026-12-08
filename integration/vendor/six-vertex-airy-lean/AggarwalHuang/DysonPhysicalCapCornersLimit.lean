import AggarwalHuang.DysonCapCorners
import AggarwalHuang.PhysicalVerticalCapNorm
import AggarwalHuang.IndicatorNativeProductTransfer

/-! # Actual physical cap-corner integrals vanish for every native orientation -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_actual_physical_cap_corners_tendsto_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t a b u₁ v₁ u₂ v₂ A : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hA : 0 ≤ A) (hSource : ∀ i,|x i| ≤ A)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (S₁ S₂ : ℝ → ℂ)
    (hS₁D : Differentiable ℝ S₁) (hS₁DC : Continuous (deriv S₁))
    (hS₁0 : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hS₁U : ∀ r,0 < (S₁ r).im)
    (hS₁P : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hS₂D : Differentiable ℝ S₂) (hS₂DC : Continuous (deriv S₂))
    (hS₂0 : S₂ 0=stieltjesSpectralPoint u₂ v₂) (hS₂U : ∀ r,0 < (S₂ r).im)
    (hS₂P : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (cR cL : ℝ → ℝ) (left₁ left₂ reflection₁ reflection₂ reverse₁ reverse₂ : Bool)
    (hCuts : ∀ᶠ T in atTop,
      cL T < (S₁ (if left₁ then -T else T)).re ∧
      (S₁ (if left₁ then -T else T)).re < cR T ∧
      cL T < (S₂ (if left₂ then -T else T)).re ∧
      (S₂ (if left₂ then -T else T)).re < cR T) :
    let Z₁ := fun T => S₁ (if left₁ then -T else T)
    let Z₂ := fun T => S₂ (if left₂ then -T else T)
    let C := fun T => physicalVerticalCap (Z₁ T).re (Z₁ T).im reflection₁ reverse₁
    let D := fun T => physicalVerticalCap (Z₂ T).re (Z₂ T).im reflection₂ reverse₂
    let K := fun T (w z : ℂ) => dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) w z
    Tendsto (fun T => (C T).2.2.integral (fun w => (D T).2.2.integral (K T w))) atTop (𝓝 0) := by
  intro Z₁ Z₂ C D K
  let B := fun T (p : ℝ×ℝ) => dysonConjugateIf reflection₁ I*dysonConjugateIf reflection₂ I*
    K T (dysonConjugateIf reflection₁ (((Z₁ T).re:ℂ)+(p.1:ℂ)*I))
      (dysonConjugateIf reflection₂ (((Z₂ T).re:ℂ)+(p.2:ℂ)*I))
  let F := fun T => ((Icc 0 (Z₁ T).im) ×ˢ (Icc 0 (Z₂ T).im)).indicator (B T)
  let μ := fun T => (volume.restrict (Icc 0 (Z₁ T).im)).prod (volume.restrict (Icc 0 (Z₂ T).im))
  have hSrc := dyson_actual_cap_corners_tendsto_zero x ht hab hv₁ hv₂ hMass₁ hMass₂ hA hSource
    GA GB hBA hVA hMA hBB hVB hMB S₁ S₂ hS₁D hS₁DC hS₁0 hS₁U hS₁P
    hS₂D hS₂DC hS₂0 hS₂U hS₂P cR cL left₁ left₂ reflection₁ reflection₂ hCuts
  have hI : ∀ᶠ T in atTop,Integrable (F T) (volume.prod volume) := by
    cases reflection₁ <;> cases reflection₂ <;> exact hSrc.1
  have hM : Tendsto (fun T => ∫ p,‖F T p‖ ∂volume.prod volume) atTop (𝓝 0) := by
    cases reflection₁ <;> cases reflection₂ <;> exact hSrc.2.1
  have hData : ∀ᶠ T in atTop,Integrable (B T) (μ T) ∧
      (∫ p,‖B T p‖ ∂μ T)=∫ p,‖F T p‖ ∂volume.prod volume := by
    filter_upwards [hI] with T hT
    exact native_product_integrable_and_norm_eq_indicator measurableSet_Icc measurableSet_Icc (B T) hT
  have hMass : Tendsto (fun T => ∫ p,‖B T p‖ ∂μ T) atTop (𝓝 0) :=
    hM.congr' (hData.mono fun _ h => h.2.symm)
  have hPhysical : ∀ᶠ T in atTop,
      ‖(C T).2.2.integral (fun w => (D T).2.2.integral (K T w))‖ ≤ ∫ p,‖B T p‖ ∂μ T := by
    filter_upwards [hData] with T hT
    exact physical_cap_corner_integral_norm_le (K T) (Z₁ T).re (Z₁ T).im (Z₂ T).re (Z₂ T).im
      (hS₁U _).le (hS₂U _).le reflection₁ reflection₂ reverse₁ reverse₂ hT.1
  exact squeeze_zero_norm' hPhysical hMass

end
end AggarwalHuang
