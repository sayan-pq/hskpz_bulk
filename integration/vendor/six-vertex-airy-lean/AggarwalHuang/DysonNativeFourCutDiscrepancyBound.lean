import AggarwalHuang.DysonScaledNativeFiniteCutDiscrepancy
import AggarwalHuang.DysonSourceCombinedCrossIntrinsicCoreBound

/-! # True finite four-sheet bounds for the original one-sided cut errors -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem dysonCovarianceOuterPrefactor_ne_zero {t : ℝ} (ht : 0 < t) :
    dysonCovarianceOuterPrefactor t ≠ 0 := by
  unfold dysonCovarianceOuterPrefactor
  apply pow_ne_zero
  apply mul_ne_zero
  · apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  · apply inv_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem DysonContourArc.norm_scaled_four_reflected_of_scaled_product_bound
    {a b c d B : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (F : ℂ → ℂ → ℂ) (α : ℂ) (hα : α ≠ 0)
    (h : ∀ e f : Bool,
      Integrable (fun p => α*dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) F p)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) ∧
      (∫ p,‖α*dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) F p‖
        ∂(volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) ≤ B) :
    (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) ∧
      ‖α*nativeFourReflectedDoubleIntegral U V F‖ ≤ 4*B := by
  have hI (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    have hh := (h e f).1.const_mul α⁻¹
    simpa only [←mul_assoc,inv_mul_cancel₀ hα,one_mul] using hh
  exact ⟨hI,U.norm_scaled_four_reflected_double_integral_le V hab hcd F α hI
    (fun e f => (h e f).2)⟩

theorem DysonDescentGraphPhaseData.native_four_own_core_cut_discrepancy_finite_far_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s,0 < (Sa s).im)
    (hPhaseA : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb) (hDerivB : Continuous (deriv Sb))
    (hZeroB : Sb 0=stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s,0 < (Sb s).im)
    (hPhaseB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ)) (T : ℝ) (hTcut : dysonResidueRadialCutoff x u₂ v₂ P ≤ T) (left : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let l := if left then -T else rb
    let r := if left then -rb else T
    let U := c1DysonContourArc Sb hDiffB hDerivB l r
    let V := c1DysonContourArc Sa hDiffA hDerivA (-ra) ra
    let F₁ := dysonOneSidedFarCoreCutDiscrepancy x D.graph DB.graph t
      (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) true
    let F₂ := dysonOneSidedFarCoreCutDiscrepancy x DB.graph D.graph t
      (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) false
    (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) F₁)
      ((volume.restrict (Ioc l r)).prod (volume.restrict (Ioc (-ra) ra)))) ∧
    ‖dysonCovarianceOuterPrefactor t*nativeFourReflectedDoubleIntegral U V F₁‖ ≤
      4*((10^25:ℝ)*(Real.log P)^4) ∧
    (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then V.conjugate else V) (if f then U.conjugate else U) F₂)
      ((volume.restrict (Ioc (-ra) ra)).prod (volume.restrict (Ioc l r)))) ∧
    ‖dysonCovarianceOuterPrefactor t*nativeFourReflectedDoubleIntegral V U F₂‖ ≤
      4*((10^25:ℝ)*(Real.log P)^4) := by
  intro ra rb l r U V F₁ F₂
  have hP0 : 0 < P := by linarith only [hP]
  have hra := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1
  have hOrder : l ≤ r := by
    cases left
    · exact hTcut
    · exact neg_le_neg hTcut
  have hMeasure : dysonFiniteRadialFarInterval rb T left=Ioc l r := by
    cases left <;> rfl
  have hRate (first f g : Bool) := D.scaled_native_own_core_cut_discrepancy_finite_far_integrable_bound
    DB k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft Sb hDiffB hZeroB hUpperB hPhaseB
    T first left f g
  have hFirst (e f : Bool) :
      Integrable (fun p => dysonCovarianceOuterPrefactor t*dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) F₁ p)
        ((volume.restrict (Ioc l r)).prod (volume.restrict (Ioc (-ra) ra))) ∧
      (∫ p,‖dysonCovarianceOuterPrefactor t*dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) F₁ p‖
        ∂(volume.restrict (Ioc l r)).prod (volume.restrict (Ioc (-ra) ra))) ≤ (10^25:ℝ)*(Real.log P)^4 := by
    have hh := (hRate true e f).2
    change Integrable (fun p : ℝ×ℝ =>
      dysonScaledNativeOwnCoreCutDiscrepancy x D.graph DB.graph t (dysonGraphEdge t x u₁ v₁)
        (dysonGraphEdge t x u₂ v₂) Sa Sb true e f (p.2,p.1))
        ((volume.restrict (dysonFiniteRadialFarInterval rb T left)).prod (volume.restrict (Ioc (-ra) ra))) ∧ _ at hh
    rw [hMeasure] at hh
    convert hh using 1 <;> cases e <;> cases f <;> rfl
  have hSecond (e f : Bool) :
      Integrable (fun p => dysonCovarianceOuterPrefactor t*dysonNativeProductKernel
        (if e then V.conjugate else V) (if f then U.conjugate else U) F₂ p)
        ((volume.restrict (Ioc (-ra) ra)).prod (volume.restrict (Ioc l r))) ∧
      (∫ p,‖dysonCovarianceOuterPrefactor t*dysonNativeProductKernel
        (if e then V.conjugate else V) (if f then U.conjugate else U) F₂ p‖
        ∂(volume.restrict (Ioc (-ra) ra)).prod (volume.restrict (Ioc l r))) ≤ (10^25:ℝ)*(Real.log P)^4 := by
    have hh := (hRate false f e).1
    change Integrable (dysonScaledNativeOwnCoreCutDiscrepancy x D.graph DB.graph t (dysonGraphEdge t x u₁ v₁)
        (dysonGraphEdge t x u₂ v₂) Sa Sb false f e)
        ((volume.restrict (Ioc (-ra) ra)).prod (volume.restrict (dysonFiniteRadialFarInterval rb T left))) ∧ _ at hh
    rw [hMeasure] at hh
    convert hh using 1 <;> cases e <;> cases f <;> rfl
  have h₁ := U.norm_scaled_four_reflected_of_scaled_product_bound V hOrder (neg_le_self hra.le)
    F₁ (dysonCovarianceOuterPrefactor t) (dysonCovarianceOuterPrefactor_ne_zero ht) hFirst
  have h₂ := V.norm_scaled_four_reflected_of_scaled_product_bound U (neg_le_self hra.le) hOrder
    F₂ (dysonCovarianceOuterPrefactor t) (dysonCovarianceOuterPrefactor_ne_zero ht) hSecond
  exact ⟨h₁.1,h₁.2,h₂.1,h₂.2⟩

end
end AggarwalHuang
