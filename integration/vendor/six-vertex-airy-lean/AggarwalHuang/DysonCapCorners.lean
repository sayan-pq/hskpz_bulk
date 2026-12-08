import AggarwalHuang.DysonSameSideCapCorners
import AggarwalHuang.ClosingQuadrantDecomposition

/-! # All actual closing-cap corners vanish without a quadrant restriction -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem dyson_actual_cap_corners_tendsto_zero {m : ℕ}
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
    (cR cL : ℝ → ℝ) (left₁ left₂ reflection₁ reflection₂ : Bool)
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
    let K := fun T (z : ℂ × ℂ) =>
      dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) z.1 z.2
    let F := fun T => ((Icc 0 (Z₁ T).im) ×ˢ (Icc 0 (Z₂ T).im)).indicator
      (fun p : ℝ × ℝ => (U T).velocity p.1*(V T).velocity p.2*K T ((U T).path p.1,(V T).path p.2))
    (∀ᶠ T in atTop,Integrable (F T) (volume.prod volume)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂volume.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun T => (V T).integral (fun z => (U T).integral (fun w => K T (w,z)))) atTop (𝓝 0) := by
  intro Z₁ Z₂ U V K F
  let QLL := realClosingStrip true 0 ×ˢ realClosingStrip true 0
  let QRR := realClosingStrip false 0 ×ˢ realClosingStrip false 0
  let QLR := oppositeClosingQuadrant true
  let QRL := oppositeClosingQuadrant false
  let Fq := fun (Q : Set (ℂ × ℂ)) (T : ℝ) =>
    ((Icc 0 (Z₁ T).im) ×ˢ (Icc 0 (Z₂ T).im)).indicator
      (fun p : ℝ × ℝ => (U T).velocity p.1*(V T).velocity p.2*
        Q.indicator (K T) ((U T).path p.1,(V T).path p.2))
  have hCutsWeak : ∀ᶠ T in atTop,
      cL T < (S₁ (if left₁ then -T else T)).re ∧
      (S₁ (if left₁ then -T else T)).re ≤ cR T ∧
      cL T < (S₂ (if left₂ then -T else T)).re ∧
      (S₂ (if left₂ then -T else T)).re ≤ cR T :=
    hCuts.mono fun _ h => ⟨h.1,h.2.1.le,h.2.2.1,h.2.2.2.le⟩
  have hLL := dyson_actual_same_side_cap_corners_tendsto_zero x ht hab hv₁ hv₂ hMass₁ hMass₂
    hA hSource GA GB hBA hVA hMA hBB hVB hMB S₁ S₂ hS₁D hS₁DC hS₁0 hS₁U hS₁P
    hS₂D hS₂DC hS₂0 hS₂U hS₂P cR cL left₁ left₂ reflection₁ reflection₂ true hCutsWeak
  have hRR := dyson_actual_same_side_cap_corners_tendsto_zero x ht hab hv₁ hv₂ hMass₁ hMass₂
    hA hSource GA GB hBA hVA hMA hBB hVB hMB S₁ S₂ hS₁D hS₁DC hS₁0 hS₁U hS₁P
    hS₂D hS₂DC hS₂0 hS₂U hS₂P cR cL left₁ left₂ reflection₁ reflection₂ false hCutsWeak
  have hLR := dyson_actual_opposite_cap_corners_tendsto_zero x ht hab hv₁ hv₂ hSource GA GB
    hBA hVA hMA hBB hVB hMB S₁ S₂ hS₁D.continuous hS₂D.continuous hS₁U hS₂U hS₁P hS₂P
    cR cL left₁ left₂ reflection₁ reflection₂ true hCuts
  have hRL := dyson_actual_opposite_cap_corners_tendsto_zero x ht hab hv₁ hv₂ hSource GA GB
    hBA hVA hMA hBB hVB hMB S₁ S₂ hS₁D.continuous hS₂D.continuous hS₁U hS₂U hS₁P hS₂P
    cR cL left₁ left₂ reflection₁ reflection₂ false hCuts
  have hILLI : ∀ᶠ T in atTop,Integrable (Fq QLL T) (volume.prod volume) := hLL.1
  have hIRRI : ∀ᶠ T in atTop,Integrable (Fq QRR T) (volume.prod volume) := hRR.1
  have hILRI : ∀ᶠ T in atTop,Integrable (Fq QLR T) (volume.prod volume) := hLR.1
  have hIRLI : ∀ᶠ T in atTop,Integrable (Fq QRL T) (volume.prod volume) := hRL.1
  let M := fun T => (∫ p,‖Fq QLL T p‖ ∂volume.prod volume)+
    (∫ p,‖Fq QRR T p‖ ∂volume.prod volume)+
    (∫ p,‖Fq QLR T p‖ ∂volume.prod volume)+
    (∫ p,‖Fq QRL T p‖ ∂volume.prod volume)
  have hmLL : Tendsto (fun T => ∫ p,‖Fq QLL T p‖ ∂volume.prod volume) atTop (𝓝 0) := hLL.2.1
  have hmRR : Tendsto (fun T => ∫ p,‖Fq QRR T p‖ ∂volume.prod volume) atTop (𝓝 0) := hRR.2.1
  have hmLR : Tendsto (fun T => ∫ p,‖Fq QLR T p‖ ∂volume.prod volume) atTop (𝓝 0) := hLR.2.1
  have hmRL : Tendsto (fun T => ∫ p,‖Fq QRL T p‖ ∂volume.prod volume) atTop (𝓝 0) := hRL.2.1
  have hM : Tendsto M atTop (𝓝 0) := by
    simpa only [M,add_zero] using ((hmLL.add hmRR).add hmLR).add hmRL
  obtain ⟨_,_,hY₁,_,_⟩ := dyson_radial_endpoint_real_growth_controls_parameter x ht hv₁ A hSource
    S₁ hS₁D.continuous hS₁U hS₁P left₁
  obtain ⟨_,_,hY₂,_,_⟩ := dyson_radial_endpoint_real_growth_controls_parameter x ht hv₂ A hSource
    S₂ hS₂D.continuous hS₂U hS₂P left₂
  have hCoord₁ (T y : ℝ) : ((U T).path y).re=(Z₁ T).re := by
    cases reflection₁ <;> simp [U,DysonContourArc.conjugate,VerticalGraph.arc,VerticalGraph.vertical,
      verticalLinePoint,Complex.mul_re]
  have hCoord₂ (T y : ℝ) : ((V T).path y).re=(Z₂ T).re := by
    cases reflection₂ <;> simp [V,DysonContourArc.conjugate,VerticalGraph.arc,VerticalGraph.vertical,
      verticalLinePoint,Complex.mul_re]
  have hEq : ∀ᶠ T in atTop,F T=fun p => Fq QLL T p+Fq QRR T p+Fq QLR T p+Fq QRL T p := by
    filter_upwards [hY₁.eventually_ge_atTop 1,hY₂.eventually_ge_atTop 1] with T h₁ h₂
    funext p
    have hNe₁ : ((U T).path p.1).re ≠ 0 := by
      rw [hCoord₁]
      intro h
      change 1 ≤ |(Z₁ T).re| at h₁
      rw [h,abs_zero] at h₁
      linarith only [h₁]
    have hNe₂ : ((V T).path p.2).re ≠ 0 := by
      rw [hCoord₂]
      intro h
      change 1 ≤ |(Z₂ T).re| at h₂
      rw [h,abs_zero] at h₂
      linarith only [h₂]
    have hParts := closing_quadrant_indicator_sum (K T) ((U T).path p.1,(V T).path p.2) hNe₁ hNe₂
    change QLL.indicator (K T) _+QRR.indicator (K T) _+
      QLR.indicator (K T) _+QRL.indicator (K T) _=K T _ at hParts
    by_cases hp : p ∈ (Icc 0 (Z₁ T).im) ×ˢ (Icc 0 (Z₂ T).im)
    · dsimp only [F,Fq]
      rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp,Set.indicator_of_mem hp,
        Set.indicator_of_mem hp,Set.indicator_of_mem hp]
      rw [←hParts]
      ring
    · dsimp only [F,Fq]
      rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp,Set.indicator_of_notMem hp,
        Set.indicator_of_notMem hp,Set.indicator_of_notMem hp]
      simp only [add_zero]
  have hData : ∀ᶠ T in atTop,Integrable (F T) (volume.prod volume) ∧
      (∫ p,‖F T p‖ ∂volume.prod volume) ≤ M T := by
    filter_upwards [hILLI,hIRRI,hILRI,hIRLI,hEq] with T hIll hIrr hIlr hIrl hF
    have hI : Integrable (F T) (volume.prod volume) := by
      rw [hF]
      exact ((hIll.add hIrr).add hIlr).add hIrl
    refine ⟨hI,?_⟩
    have hDom (p : ℝ × ℝ) : ‖F T p‖ ≤
        ‖Fq QLL T p‖+‖Fq QRR T p‖+‖Fq QLR T p‖+‖Fq QRL T p‖ := by
      rw [hF]
      have h₁ := norm_add_le (Fq QLL T p) (Fq QRR T p)
      have h₂ := norm_add_le (Fq QLL T p+Fq QRR T p) (Fq QLR T p)
      have h₃ := norm_add_le (Fq QLL T p+Fq QRR T p+Fq QLR T p) (Fq QRL T p)
      linarith only [h₁,h₂,h₃]
    have h := integral_mono hI.norm (((hIll.norm.add hIrr.norm).add hIlr.norm).add hIrl.norm) hDom
    rw [integral_add' ((hIll.norm.add hIrr.norm).add hIlr.norm) hIrl.norm,
      integral_add' (hIll.norm.add hIrr.norm) hIlr.norm,integral_add' hIll.norm hIrr.norm] at h
    exact h
  have hMass : Tendsto (fun T => ∫ p,‖F T p‖ ∂volume.prod volume) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (hData.mono fun _ h => h.2) hM
  have hNative : ∀ᶠ T in atTop,
      ‖(V T).integral (fun z => (U T).integral (fun w => K T (w,z)))‖ ≤ ∫ p,‖F T p‖ ∂volume.prod volume := by
    filter_upwards [hData] with T hT
    rw [(U T).integral_integral_eq_rectangle (hS₁U _).le (hS₂U _).le (V T) (K T) hT.1]
    exact norm_integral_le_integral_norm _
  exact ⟨hData.mono fun _ h => h.1,hMass,squeeze_zero_norm' hNative hMass⟩

end
end AggarwalHuang
