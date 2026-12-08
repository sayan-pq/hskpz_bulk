import AggarwalHuang.DysonOppositeCapCrossBound
import AggarwalHuang.DysonRadialEndpointPolynomialGrowth
import AggarwalHuang.DysonCombinedCrossMeasurable
import AggarwalHuang.DysonArcProductIntegrability
import AggarwalHuang.ClosingStripMaskElimination
import AggarwalHuang.PolynomialGaussianTailLimit

/-! # Actual opposite-side closing-cap corners have vanishing joint absolute mass -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

def oppositeClosingQuadrant (forward : Bool) : Set (ℂ × ℂ) :=
  if forward then realClosingStrip true 0 ×ˢ realClosingStrip false 0
  else realClosingStrip false 0 ×ˢ realClosingStrip true 0

theorem measurableSet_oppositeClosingQuadrant (forward : Bool) : MeasurableSet (oppositeClosingQuadrant forward) := by
  have hLeft : MeasurableSet (realClosingStrip true 0) := by
    change MeasurableSet {z : ℂ | z.re ≤ -(0:ℝ)}
    exact measurableSet_le Complex.measurable_re measurable_const
  have hRight : MeasurableSet (realClosingStrip false 0) := by
    change MeasurableSet {z : ℂ | (0:ℝ) ≤ z.re}
    exact measurableSet_le measurable_const Complex.measurable_re
  cases forward
  · exact hRight.prod hLeft
  · exact hLeft.prod hRight

theorem dyson_actual_opposite_cap_corners_tendsto_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t a b u₁ v₁ u₂ v₂ A : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hSource : ∀ i,|x i| ≤ A)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hS₁U : ∀ r,0 < (S₁ r).im) (hS₂U : ∀ r,0 < (S₂ r).im)
    (hS₁P : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hS₂P : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (cR cL : ℝ → ℝ) (left₁ left₂ reflection₁ reflection₂ forward : Bool)
    (hCuts : ∀ᶠ T in atTop,
      cL T < (S₁ (if left₁ then -T else T)).re ∧
      (S₁ (if left₁ then -T else T)).re < cR T ∧
      cL T < (S₂ (if left₂ then -T else T)).re ∧
      (S₂ (if left₂ then -T else T)).re < cR T) :
    let Z₁ := fun T => S₁ (if left₁ then -T else T)
    let Z₂ := fun T => S₂ (if left₂ then -T else T)
    let U := fun T =>
      let cap := (VerticalGraph.vertical (Z₁ T).re).arc 0 (Z₁ T).im
      if reflection₁ then cap.conjugate else cap
    let V := fun T =>
      let cap := (VerticalGraph.vertical (Z₂ T).re).arc 0 (Z₂ T).im
      if reflection₂ then cap.conjugate else cap
    let K := fun T => (oppositeClosingQuadrant forward).indicator (fun z : ℂ × ℂ =>
      dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) z.1 z.2)
    let F := fun T => ((Icc 0 (Z₁ T).im) ×ˢ (Icc 0 (Z₂ T).im)).indicator
      (fun p : ℝ × ℝ => (U T).velocity p.1*(V T).velocity p.2*K T ((U T).path p.1,(V T).path p.2))
    (∀ᶠ T in atTop,Integrable (F T) (volume.prod volume)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂volume.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun T => (V T).integral (fun z => (U T).integral (fun w => K T (w,z)))) atTop (𝓝 0) := by
  intro Z₁ Z₂ U V K F
  obtain ⟨_,_,hY₁,hH₁,_⟩ := dyson_radial_endpoint_real_growth_controls_parameter x ht hv₁ A hSource
    S₁ hS₁ hS₁U hS₁P left₁
  obtain ⟨_,_,hY₂,hH₂,_⟩ := dyson_radial_endpoint_real_growth_controls_parameter x ht hv₂ A hSource
    S₂ hS₂ hS₂U hS₂P left₂
  let L := fun T => min |(Z₁ T).re| |(Z₂ T).re|
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let NA := ∫ y,‖GA.velocity y*Fa (GA.path y)‖
  let NB := ∫ y,‖GB.velocity y*Fb (GB.path y)‖
  let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
  let B := fun T => C*(NA+NB)*Real.exp (-(L T)^2/(16*t))
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hY₁.eventually_ge_atTop M,hY₂.eventually_ge_atTop M] with T h₁ h₂
    exact le_min h₁ h₂
  have hBudget : Tendsto B atTop (𝓝 0) := by
    have h := tendsto_polynomial_gaussian_budget L hL (C*(NA+NB)) 0 (by positivity : 0 < (16*t)⁻¹)
    simpa only [B,pow_zero,mul_one,one_mul,div_eq_mul_inv,neg_mul,mul_neg,mul_comm] using h
  have hCoord₁ (T y : ℝ) : ((U T).path y).re=(Z₁ T).re ∧ |((U T).path y).im|=|y| := by
    cases reflection₁ <;> simp [U,DysonContourArc.conjugate,VerticalGraph.arc,VerticalGraph.vertical,
      verticalLinePoint,Complex.mul_re,Complex.mul_im]
  have hCoord₂ (T y : ℝ) : ((V T).path y).re=(Z₂ T).re ∧ |((V T).path y).im|=|y| := by
    cases reflection₂ <;> simp [V,DysonContourArc.conjugate,VerticalGraph.arc,VerticalGraph.vertical,
      verticalLinePoint,Complex.mul_re,Complex.mul_im]
  have hLength₁ (T : ℝ) : (∫ y in (0:ℝ)..(Z₁ T).im,‖(U T).velocity y‖)=(Z₁ T).im := by
    cases reflection₁ <;> simp [U,VerticalGraph.arc,VerticalGraph.vertical,DysonContourArc.conjugate,
      intervalIntegral.integral_const,smul_eq_mul]
  have hLength₂ (T : ℝ) : (∫ y in (0:ℝ)..(Z₂ T).im,‖(V T).velocity y‖)=(Z₂ T).im := by
    cases reflection₂ <;> simp [V,VerticalGraph.arc,VerticalGraph.vertical,DysonContourArc.conjugate,
      intervalIntegral.integral_const,smul_eq_mul]
  have hData : ∀ᶠ T in atTop,Integrable (F T) (volume.prod volume) ∧
      (∫ p,‖F T p‖ ∂volume.prod volume) ≤ B T ∧
      ‖(V T).integral (fun z => (U T).integral (fun w => K T (w,z)))‖ ≤ B T := by
    filter_upwards [hL.eventually_ge_atTop 4,hL.eventually_ge_atTop (2*|a|),
      hL.eventually_ge_atTop (2*|b|),hL.eventually_ge_atTop (A+1),
      hL.eventually_ge_atTop (max (BA+1) (BB+1)),hCuts,
      hH₁.eventually_le_const (by norm_num : (0:ℝ)<1),
      hH₂.eventually_le_const (by norm_num : (0:ℝ)<1)] with T hLT ha hb hA hG hCut hThin₁ hThin₂
    have hMeas : Measurable (K T) :=
      (measurable_dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T)).indicator
        (measurableSet_oppositeClosingQuadrant forward)
    have hB : 0 ≤ B T := by
      have hNA : 0 ≤ NA := integral_nonneg (fun _ => norm_nonneg _)
      have hNB : 0 ≤ NB := integral_nonneg (fun _ => norm_nonneg _)
      dsimp only [B,C]
      positivity
    have hPoint (p : ℝ) (hp : p ∈ Icc 0 (Z₁ T).im) (q : ℝ) (hq : q ∈ Icc 0 (Z₂ T).im) :
        ‖K T ((U T).path p,(V T).path q)‖ ≤ B T := by
      by_cases hMem : ((U T).path p,(V T).path q) ∈ oppositeClosingQuadrant forward
      · rw [show K T=((oppositeClosingQuadrant forward).indicator _) from rfl,Set.indicator_of_mem hMem]
        have hFar₁ : L T ≤ |((U T).path p).re| := by rw [(hCoord₁ T p).1];exact min_le_left _ _
        have hFar₂ : L T ≤ |((V T).path q).re| := by rw [(hCoord₂ T q).1];exact min_le_right _ _
        have hOpp : if forward then ((U T).path p).re ≤ -L T ∧ L T ≤ ((V T).path q).re
            else L T ≤ ((U T).path p).re ∧ ((V T).path q).re ≤ -L T := by
          cases forward <;> change _ ∧ _ at hMem ⊢
          · change 0 ≤ ((U T).path p).re ∧ ((V T).path q).re ≤ -0 at hMem
            simp only [neg_zero] at hMem
            rw [abs_of_nonneg hMem.1] at hFar₁
            rw [abs_of_nonpos hMem.2] at hFar₂
            exact ⟨hFar₁,by linarith only [hFar₂]⟩
          · change ((U T).path p).re ≤ -0 ∧ 0 ≤ ((V T).path q).re at hMem
            simp only [neg_zero] at hMem
            rw [abs_of_nonpos hMem.1] at hFar₁
            rw [abs_of_nonneg hMem.2] at hFar₂
            exact ⟨by linarith only [hFar₁],hFar₂⟩
        exact norm_dyson_combined_cross_opposite_caps_le x ht hab hLT ha hb hSource hA GA GB
          hBA hVA hMA hBB hVB hMB hG (cR T) (cL T) ((U T).path p) ((V T).path q) forward hOpp
          (by rw [(hCoord₁ T p).1];exact hCut.2.1)
          (by rw [(hCoord₂ T q).1];exact hCut.2.2.2)
          (by rw [(hCoord₁ T p).1];exact hCut.1)
          (by rw [(hCoord₂ T q).1];exact hCut.2.2.1)
          (by rw [(hCoord₁ T p).2,abs_of_nonneg hp.1];exact hp.2.trans hThin₁)
          (by rw [(hCoord₂ T q).2,abs_of_nonneg hq.1];exact hq.2.trans hThin₂)
      · rw [show K T=((oppositeClosingQuadrant forward).indicator _) from rfl,Set.indicator_of_notMem hMem,norm_zero]
        exact hB
    have hProd := (U T).integrable_product_of_bounded_kernel (hS₁U _).le (hS₂U _).le (V T) (K T) hMeas hB hPoint
    have hSmall : B T*(∫ y in (0:ℝ)..(Z₁ T).im,‖(U T).velocity y‖)*
        (∫ y in (0:ℝ)..(Z₂ T).im,‖(V T).velocity y‖) ≤ B T := by
      rw [hLength₁,hLength₂]
      have h := mul_le_mul hThin₁ hThin₂ (hS₂U _).le (by norm_num : (0:ℝ) ≤ 1)
      nlinarith only [mul_le_mul_of_nonneg_left h hB]
    exact ⟨hProd.1,hProd.2.trans hSmall,
      ((U T).norm_integral_integral_le_of_bounded_kernel (hS₁U _).le (hS₂U _).le (V T) (K T) hMeas hB hPoint).trans hSmall⟩
  exact ⟨hData.mono fun _ h => h.1,
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (hData.mono fun _ h => h.2.1) hBudget,
    squeeze_zero_norm' (hData.mono fun _ h => h.2.2) hBudget⟩

end
end AggarwalHuang
