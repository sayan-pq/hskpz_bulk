import AggarwalHuang.DysonSecondCloseCapNativeLimit
import AggarwalHuang.ClosingStripMaskElimination

/-! # The actual second-variable close-cap contribution without auxiliary masks -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem dyson_actual_second_close_cap_piece_tendsto_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t a b ue ve uo vo A : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hve : 0 < ve) (hvo : 0 < vo) (hMass : dysonHeightMass x uo vo=t⁻¹)
    (hA : 0 ≤ A) (hSource : ∀ i,|x i| ≤ A)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume) (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume) (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (Se : ℝ → ℂ) (hSe : Continuous Se) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ue ve) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x ue ve) x (stieltjesSpectralPoint ue ve)+
        ((‖dysonSaddleHessian x ue ve‖*r^2/2:ℝ):ℂ))
    (So : ℝ → ℂ) (hSoD : Differentiable ℝ So) (hSoDC : Continuous (deriv So))
    (hSo0 : So 0=stieltjesSpectralPoint uo vo) (hSoU : ∀ r,0 < (So r).im)
    (hSoP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x uo vo) x (So r)=
      finiteDysonPhase t (dysonGraphEdge t x uo vo) x (stieltjesSpectralPoint uo vo)+
        ((‖dysonSaddleHessian x uo vo‖*r^2/2:ℝ):ℂ))
    (cR cL : ℝ → ℝ) (endpointLeft capReflection outerReflection stripLeft : Bool)
    (hCuts : ∀ᶠ T in atTop,
      cL T < (Se (if endpointLeft then -T else T)).re ∧
      (Se (if endpointLeft then -T else T)).re ≤ cR T ∧
      ∀ r : ℝ,|r| ≤ T → cL T < (So r).re ∧ (So r).re ≤ cR T) :
    let Z := fun T => Se (if endpointLeft then -T else T)
    let Y := fun T => |(Z T).re|
    let U := fun T =>
      let core := c1DysonContourArc So hSoD hSoDC (-T) T
      if outerReflection then core.conjugate else core
    let V := fun T =>
      let cap := (VerticalGraph.vertical (Z T).re).arc 0 (Z T).im
      if capReflection then cap.conjugate else cap
    let R := fun T => realClosingStrip stripLeft (Y T/2)
    let K := fun T => (R T ×ˢ R T).indicator (fun z : ℂ × ℂ =>
      dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) z.1 z.2)
    let F := fun T => ((Icc (-T) T) ×ˢ (Icc 0 (Z T).im)).indicator
      (fun p : ℝ × ℝ => (U T).velocity p.1*(V T).velocity p.2*K T ((U T).path p.1,(V T).path p.2))
    (∀ᶠ T in atTop,Integrable (F T) (volume.prod volume)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂volume.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun T => (V T).integral (fun z => (U T).integral (fun w => K T (w,z)))) atTop (𝓝 0) := by
  intro Z Y U V R K F
  obtain ⟨C,hC,hCover,hMasked⟩ := dyson_actual_second_close_cap_native_mass_tendsto_zero x ht hab hve hvo hMass hA hSource
    GA GB hBA hVA hMA hBB hVB hMB Se hSe hSeU hSeP So hSoD hSoDC hSo0 hSoU hSoP
    cR cL endpointLeft capReflection outerReflection stripLeft
  let L := fun T => Y T/2
  let X := fun T => (C+1)*(1+Y T)^2
  let S := fun T => if stripLeft then leftClosingStrip (L T) (X T) (cR T) (cL T)
    else rightClosingStrip (L T) (X T) (cR T) (cL T)
  let Km := fun T => (S T ×ˢ S T).indicator (fun z : ℂ × ℂ =>
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) z.1 z.2)
  let Fm := fun T => ((Icc (-T) T) ×ˢ (Icc 0 (Z T).im)).indicator
    (fun p : ℝ × ℝ => (U T).velocity p.1*(V T).velocity p.2*Km T ((U T).path p.1,(V T).path p.2))
  have hMI : (∀ᶠ T in atTop,Integrable (Fm T) (volume.prod volume)) ∧
      Tendsto (fun T => ∫ p,‖Fm T p‖ ∂volume.prod volume) atTop (𝓝 0) := ⟨hMasked.1,hMasked.2.1⟩
  obtain ⟨_,_,hY,hHeight,_⟩ := dyson_radial_endpoint_real_growth_controls_parameter x ht hve A hSource Se hSe hSeU hSeP endpointLeft
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hY.eventually_ge_atTop (2*M)] with T hT
    dsimp only [L]
    linarith only [hT]
  let E := dysonGraphEdge t x uo vo
  let θ := (finiteDysonPhase t E x (stieltjesSpectralPoint uo vo)).im
  have hOuterPhase (r : ℝ) : (finiteDysonPhase t E x (So r)).im=θ := by
    rw [hSoP]
    simp only [Complex.add_im,Complex.ofReal_im,add_zero]
    rfl
  have hOuterThin : ∀ᶠ T in atTop,∀ r : ℝ,L T ≤ |(So r).re| → |(So r).im| ≤ 1 := by
    filter_upwards [hL.eventually_ge_atTop (|E|+t*((m+1:ℕ):ℝ)*Real.pi+t*|θ|+1)] with T hT
    intro r hr
    rw [abs_of_pos (hSoU r)]
    apply im_le_one_of_phase_im_fixed_and_abs_re_far x ht (hSoU r).le (hOuterPhase r)
    have h := hT.trans hr
    nlinarith only [h]
  have hCapCoord (T y : ℝ) : ((V T).path y).re=(Z T).re ∧ |((V T).path y).im|=|y| := by
    cases capReflection <;> simp [V,DysonContourArc.conjugate,VerticalGraph.arc,VerticalGraph.vertical,
      verticalLinePoint,Complex.mul_re,Complex.mul_im]
  have hOuterCoord (T r : ℝ) : ((U T).path r).re=(So r).re ∧ |((U T).path r).im|=|(So r).im| := by
    cases outerReflection <;> simp [U,DysonContourArc.conjugate,c1DysonContourArc]
  have hEq : ∀ᶠ T in atTop,Fm T=F T := by
    filter_upwards [hCuts,hCover,hOuterThin,hHeight.eventually_le_const (by norm_num : (0:ℝ)<1)]
      with T hCut hCov hThin hCapThin
    funext p
    let D := (Icc (-T) T) ×ˢ (Icc 0 (Z T).im)
    by_cases hp : p ∈ D
    · have hr : |p.1| ≤ T := abs_le.mpr ⟨hp.1.1,hp.1.2⟩
      have hY0 : 0 ≤ Y T := abs_nonneg _
      have hYB : Y T ≤ X T := by
        have hBase : Y T ≤ (1+Y T)^2 := by nlinarith only [hY0,sq_nonneg (Y T)]
        have hScale := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ C+1 by linarith only [hC]) (sq_nonneg (1+Y T))
        exact hBase.trans (by simpa only [one_mul] using hScale)
      have hX₁ : |((V T).path p.2).re| ≤ X T := by rw [(hCapCoord T p.2).1];exact hYB
      have hX₂ : |((U T).path p.1).re| ≤ X T := by
        rw [(hOuterCoord T p.1).1]
        exact (Complex.abs_re_le_norm _).trans ((hCov p.1 hr).trans
          (mul_le_mul_of_nonneg_right (by linarith only [] : C ≤ C+1) (sq_nonneg _)))
      have hThin₁ : (V T).path p.2 ∈ realClosingStrip stripLeft (L T) → |((V T).path p.2).im| ≤ 1 := by
        intro _
        rw [(hCapCoord T p.2).2,abs_of_nonneg hp.2.1]
        exact hp.2.2.trans hCapThin
      have hThin₂ : (U T).path p.1 ∈ realClosingStrip stripLeft (L T) → |((U T).path p.1).im| ≤ 1 := by
        intro hReal
        have hFar := realClosingStrip_abs_re_ge hReal
        rw [(hOuterCoord T p.1).1] at hFar
        rw [(hOuterCoord T p.1).2]
        exact hThin p.1 hFar
      have hCutOuter := hCut.2.2 p.1 hr
      have hKernel := closingStrip_product_indicator_eq_realClosingStrip stripLeft
        (L:=L T) (X:=X T) (cR:=cR T) (cL:=cL T)
        (fun z : ℂ × ℂ => dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) z.1 z.2)
        ((U T).path p.1) ((V T).path p.2) hX₂ hX₁
        (by rw [(hOuterCoord T p.1).1];exact hCutOuter.2)
        (by rw [(hCapCoord T p.2).1];exact hCut.2.1)
        (by rw [(hOuterCoord T p.1).1];exact hCutOuter.1)
        (by rw [(hCapCoord T p.2).1];exact hCut.1) hThin₂ hThin₁
      change Km T ((U T).path p.1,(V T).path p.2)=K T ((U T).path p.1,(V T).path p.2) at hKernel
      dsimp only [Fm,F]
      rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp,hKernel]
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
    filter_upwards [hFI,eventually_ge_atTop (0:ℝ)] with T hI hT
    rw [(U T).integral_integral_eq_rectangle (by linarith only [hT]) (hSeU _).le (V T) (K T) hI]
    exact norm_integral_le_integral_norm _
  exact ⟨hFI,hMass,squeeze_zero_norm' hNativeBound hMass⟩

end
end AggarwalHuang
