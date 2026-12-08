import AggarwalHuang.DysonClosingStripNativeFamilyLimit
import AggarwalHuang.DysonRadialClosingWindowGrowth
import AggarwalHuang.ClosingStripMaskElimination

/-! # Actual same-side closing-cap corners vanish for the combined cross kernel -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem dyson_actual_same_side_cap_corners_tendsto_zero {m : ℕ}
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
    (cR cL : ℝ → ℝ) (left₁ left₂ reflection₁ reflection₂ stripLeft : Bool)
    (hCuts : ∀ᶠ T in atTop,
      cL T < (S₁ (if left₁ then -T else T)).re ∧
      (S₁ (if left₁ then -T else T)).re ≤ cR T ∧
      cL T < (S₂ (if left₂ then -T else T)).re ∧
      (S₂ (if left₂ then -T else T)).re ≤ cR T) :
    let Z₁ := fun T => S₁ (if left₁ then -T else T)
    let Z₂ := fun T => S₂ (if left₂ then -T else T)
    let U := fun T =>
      let cap := (VerticalGraph.vertical (Z₁ T).re).arc 0 (Z₁ T).im
      if reflection₁ then cap.conjugate else cap
    let V := fun T =>
      let cap := (VerticalGraph.vertical (Z₂ T).re).arc 0 (Z₂ T).im
      if reflection₂ then cap.conjugate else cap
    let R := realClosingStrip stripLeft 0
    let K := fun T => (R ×ˢ R).indicator (fun z : ℂ × ℂ =>
      dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) z.1 z.2)
    let F := fun T => ((Icc 0 (Z₁ T).im) ×ˢ (Icc 0 (Z₂ T).im)).indicator
      (fun p : ℝ × ℝ => (U T).velocity p.1*(V T).velocity p.2*K T ((U T).path p.1,(V T).path p.2))
    (∀ᶠ T in atTop,Integrable (F T) (volume.prod volume)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂volume.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun T => (V T).integral (fun z => (U T).integral (fun w => K T (w,z)))) atTop (𝓝 0) := by
  intro Z₁ Z₂ U V R K F
  let Y₁ := fun T => |(Z₁ T).re|
  let Y₂ := fun T => |(Z₂ T).re|
  obtain ⟨C₁,hC₁,hY₁,hW₁⟩ := dyson_radial_closing_window_polynomial_growth x ht hv₁ hv₂ hMass₂
    hA hSource S₁ hS₁D.continuous hS₁U hS₁P S₂ hS₂D hS₂DC hS₂0 hS₂U hS₂P left₁
  obtain ⟨C₂,hC₂,hY₂,hW₂⟩ := dyson_radial_closing_window_polynomial_growth x ht hv₂ hv₁ hMass₁
    hA hSource S₂ hS₂D.continuous hS₂U hS₂P S₁ hS₁D hS₁DC hS₁0 hS₁U hS₁P left₂
  let C := C₁+C₂+1
  have hC : 0 < C := by dsimp only [C];linarith only [hC₁,hC₂]
  have hCOne : 1 ≤ C := by dsimp only [C];linarith only [hC₁,hC₂]
  have hC₁C : C₁ ≤ C := by dsimp only [C];linarith only [hC₂]
  have hC₂C : C₂ ≤ C := by dsimp only [C];linarith only [hC₁]
  let L := fun T => min (Y₁ T) (Y₂ T)
  let X := fun T => C*(1+L T)^2
  let S := fun T => if stripLeft then leftClosingStrip (L T) (X T) (cR T) (cL T)
    else rightClosingStrip (L T) (X T) (cR T) (cL T)
  let Km := fun T => (S T ×ˢ S T).indicator (fun z : ℂ × ℂ =>
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) z.1 z.2)
  let Fm := fun T => ((Icc 0 (Z₁ T).im) ×ˢ (Icc 0 (Z₂ T).im)).indicator
    (fun p : ℝ × ℝ => (U T).velocity p.1*(V T).velocity p.2*Km T ((U T).path p.1,(V T).path p.2))
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hY₁.eventually_ge_atTop M,hY₂.eventually_ge_atTop M] with T h₁ h₂
    exact le_min h₁ h₂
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
  have hOrder : ∀ᶠ T in atTop,(0:ℝ) ≤ (Z₁ T).im ∧ (0:ℝ) ≤ (Z₂ T).im :=
    Eventually.of_forall fun T => ⟨(hS₁U _).le,(hS₂U _).le⟩
  have hRadius : ∀ᶠ T in atTop,0 ≤ X T ∧ X T ≤ C*(1+L T)^2 :=
    Eventually.of_forall fun T => ⟨by positivity,le_refl _⟩
  have hVelocity : ∀ᶠ T in atTop,
      0 ≤ (∫ y in (0:ℝ)..(Z₁ T).im,‖(U T).velocity y‖)*(∫ y in (0:ℝ)..(Z₂ T).im,‖(V T).velocity y‖) ∧
      (∫ y in (0:ℝ)..(Z₁ T).im,‖(U T).velocity y‖)*(∫ y in (0:ℝ)..(Z₂ T).im,‖(V T).velocity y‖) ≤ 1*(1+L T)^0 := by
    filter_upwards [hW₁,hW₂] with T h₁ h₂
    rw [hLength₁,hLength₂,pow_zero,mul_one]
    exact ⟨mul_nonneg h₁.2.1 h₂.2.1,
      (mul_le_mul h₁.2.2.1 h₂.2.2.1 h₂.2.1 (by norm_num : (0:ℝ) ≤ 1)).trans_eq (by norm_num)⟩
  have hMasked := dyson_closing_strip_native_family_tendsto_zero (CW:=1) x ht hab hSource GA GB
    hBA hVA hMA hBB hVB hMB L X cR cL hL (fun _ => 0) (fun T => (Z₁ T).im)
    (fun _ => 0) (fun T => (Z₂ T).im) U V hOrder hC.le 2 0 hRadius hVelocity stripLeft
  have hMI : (∀ᶠ T in atTop,Integrable (Fm T) (volume.prod volume)) ∧
      Tendsto (fun T => ∫ p,‖Fm T p‖ ∂volume.prod volume) atTop (𝓝 0) := ⟨hMasked.1,hMasked.2.1⟩
  have hEq : ∀ᶠ T in atTop,Fm T=F T := by
    filter_upwards [hW₁,hW₂,hCuts] with T h₁ h₂ hCut
    have hT0 : 0 ≤ T := zero_le_one.trans h₁.1
    have hAbs₁ : |(if left₁ then -T else T)| ≤ T := by cases left₁ <;> simp [abs_of_nonneg hT0]
    have hAbs₂ : |(if left₂ then -T else T)| ≤ T := by cases left₂ <;> simp [abs_of_nonneg hT0]
    have hBound₁ := (Complex.abs_re_le_norm (Z₁ T)).trans (h₂.2.2.2.2.1 _ hAbs₁)
    have hBound₂ := (Complex.abs_re_le_norm (Z₂ T)).trans (h₁.2.2.2.2.1 _ hAbs₂)
    have hY₁0 : 0 ≤ Y₁ T := abs_nonneg _
    have hY₂0 : 0 ≤ Y₂ T := abs_nonneg _
    have hSmall (Y : ℝ) (hY : 0 ≤ Y) : Y ≤ C*(1+Y)^2 := by
      have h₀ : Y ≤ (1+Y)^2 := by nlinarith only [hY,sq_nonneg Y]
      exact h₀.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCOne (sq_nonneg (1+Y)))
    have hX : Y₁ T ≤ X T ∧ Y₂ T ≤ X T := by
      rcases le_total (Y₁ T) (Y₂ T) with h|h
      · have hMin : L T=Y₁ T := min_eq_left h
        rw [show X T=C*(1+Y₁ T)^2 by dsimp only [X];rw [hMin]]
        exact ⟨hSmall _ hY₁0,hBound₂.trans (mul_le_mul_of_nonneg_right hC₁C (sq_nonneg _))⟩
      · have hMin : L T=Y₂ T := min_eq_right h
        rw [show X T=C*(1+Y₂ T)^2 by dsimp only [X];rw [hMin]]
        exact ⟨hBound₁.trans (mul_le_mul_of_nonneg_right hC₂C (sq_nonneg _)),hSmall _ hY₂0⟩
    funext p
    let Q := (Icc 0 (Z₁ T).im) ×ˢ (Icc 0 (Z₂ T).im)
    by_cases hp : p ∈ Q
    · have hThin₁ : |((U T).path p.1).im| ≤ 1 := by
        rw [(hCoord₁ T p.1).2,abs_of_nonneg hp.1.1]
        exact hp.1.2.trans h₁.2.2.1
      have hThin₂ : |((V T).path p.2).im| ≤ 1 := by
        rw [(hCoord₂ T p.2).2,abs_of_nonneg hp.2.1]
        exact hp.2.2.trans h₂.2.2.1
      have hReal (W : ℂ) (hFar : L T ≤ |W.re|) :
          W ∈ realClosingStrip stripLeft (L T) ↔ W ∈ realClosingStrip stripLeft 0 := by
        have hL0 : 0 ≤ L T := le_min hY₁0 hY₂0
        cases stripLeft <;> dsimp only [realClosingStrip] <;>
          simp only [Bool.false_eq_true,if_false,if_true,mem_setOf_eq,neg_zero]
        · constructor
          · exact hL0.trans
          · intro hW
            rwa [abs_of_nonneg hW] at hFar
        · constructor
          · intro hW
            linarith only [hW,hL0]
          · intro hW
            rw [abs_of_nonpos hW] at hFar
            linarith only [hFar]
      have hFar₁ : L T ≤ |((U T).path p.1).re| := by rw [(hCoord₁ T p.1).1];exact min_le_left _ _
      have hFar₂ : L T ≤ |((V T).path p.2).re| := by rw [(hCoord₂ T p.2).1];exact min_le_right _ _
      have hKernel := closingStrip_product_indicator_eq_realClosingStrip stripLeft
        (L:=L T) (X:=X T) (cR:=cR T) (cL:=cL T)
        (fun z : ℂ × ℂ => dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) z.1 z.2)
        ((U T).path p.1) ((V T).path p.2)
        (by rw [(hCoord₁ T p.1).1];exact hX.1)
        (by rw [(hCoord₂ T p.2).1];exact hX.2)
        (by rw [(hCoord₁ T p.1).1];exact hCut.2.1)
        (by rw [(hCoord₂ T p.2).1];exact hCut.2.2.2)
        (by rw [(hCoord₁ T p.1).1];exact hCut.1)
        (by rw [(hCoord₂ T p.2).1];exact hCut.2.2.1)
        (fun _ => hThin₁) (fun _ => hThin₂)
      have hRegions : ((U T).path p.1,(V T).path p.2) ∈
          realClosingStrip stripLeft (L T) ×ˢ realClosingStrip stripLeft (L T) ↔
          ((U T).path p.1,(V T).path p.2) ∈ R ×ˢ R :=
        and_congr (hReal _ hFar₁) (hReal _ hFar₂)
      have hValue : Km T ((U T).path p.1,(V T).path p.2)=K T ((U T).path p.1,(V T).path p.2) := by
        rw [show Km T ((U T).path p.1,(V T).path p.2)=_ from hKernel]
        unfold K
        by_cases hMem : ((U T).path p.1,(V T).path p.2) ∈ R ×ˢ R
        · rw [Set.indicator_of_mem hMem,Set.indicator_of_mem (hRegions.mpr hMem)]
        · rw [Set.indicator_of_notMem hMem,Set.indicator_of_notMem (mt hRegions.mp hMem)]
      dsimp only [Fm,F]
      rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp,hValue]
    · dsimp only [Fm,F]
      rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp]
  have hFI : ∀ᶠ T in atTop,Integrable (F T) (volume.prod volume) := by
    filter_upwards [hMI.1,hEq] with T hI hF
    rwa [←hF]
  have hMass : Tendsto (fun T => ∫ p,‖F T p‖ ∂volume.prod volume) atTop (𝓝 0) := by
    apply hMI.2.congr'
    filter_upwards [hEq] with T hF
    rw [hF]
  have hNativeBound : ∀ᶠ T in atTop,
      ‖(V T).integral (fun z => (U T).integral (fun w => K T (w,z)))‖ ≤ ∫ p,‖F T p‖ ∂volume.prod volume := by
    filter_upwards [hFI] with T hI
    rw [(U T).integral_integral_eq_rectangle (hS₁U _).le (hS₂U _).le (V T) (K T) hI]
    exact norm_integral_le_integral_norm _
  exact ⟨hFI,hMass,squeeze_zero_norm' hNativeBound hMass⟩

end
end AggarwalHuang
