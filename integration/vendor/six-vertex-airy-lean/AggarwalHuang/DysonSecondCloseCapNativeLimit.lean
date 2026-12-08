import AggarwalHuang.DysonClosingStripNativeFamilyLimit
import AggarwalHuang.DysonRadialClosingWindowGrowth
import AggarwalHuang.DysonPhaseUniformFarHeight

/-! # Source-only vanishing with the closing cap in the second contour variable -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem dyson_actual_second_close_cap_native_mass_tendsto_zero {m : ℕ}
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
    (cR cL : ℝ → ℝ) (endpointLeft capReflection outerReflection stripLeft : Bool) :
    let Z := fun T => Se (if endpointLeft then -T else T)
    let Y := fun T => |(Z T).re|
    ∃ C : ℝ,0 < C ∧
      (∀ᶠ T in atTop,∀ r : ℝ,|r| ≤ T → ‖So r‖ ≤ C*(1+Y T)^2) ∧
      (let L := fun T => Y T/2
       let X := fun T => (C+1)*(1+Y T)^2
       let U := fun T =>
         let core := c1DysonContourArc So hSoD hSoDC (-T) T
         if outerReflection then core.conjugate else core
       let V := fun T =>
         let cap := (VerticalGraph.vertical (Z T).re).arc 0 (Z T).im
         if capReflection then cap.conjugate else cap
       let S := fun T => if stripLeft then leftClosingStrip (L T) (X T) (cR T) (cL T)
         else rightClosingStrip (L T) (X T) (cR T) (cL T)
       let K := fun T => (S T ×ˢ S T).indicator (fun z : ℂ × ℂ =>
         dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) z.1 z.2)
       let F := fun T => ((Icc (-T) T) ×ˢ (Icc 0 (Z T).im)).indicator
         (fun p : ℝ × ℝ => (U T).velocity p.1*(V T).velocity p.2*K T ((U T).path p.1,(V T).path p.2))
       (∀ᶠ T in atTop,Integrable (F T) (volume.prod volume)) ∧
       Tendsto (fun T => ∫ p,‖F T p‖ ∂volume.prod volume) atTop (𝓝 0) ∧
       Tendsto (fun T => (V T).integral (fun z => (U T).integral (fun w => K T (w,z)))) atTop (𝓝 0)) := by
  intro Z Y
  obtain ⟨C,hC,hY,hWindow⟩ := dyson_radial_closing_window_polynomial_growth x ht hve hvo hMass hA hSource
    Se hSe hSeU hSeP So hSoD hSoDC hSo0 hSoU hSoP endpointLeft
  refine ⟨C,hC,hWindow.mono (fun T hT => hT.2.2.2.2.1),?_⟩
  intro L X U V S K F
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hY.eventually_ge_atTop (2*M)] with T hT
    dsimp only [L]
    linarith only [hT]
  have hCapLength (T : ℝ) : (∫ y in (0:ℝ)..(Z T).im,‖(V T).velocity y‖)=(Z T).im := by
    cases capReflection <;> simp [V,VerticalGraph.arc,VerticalGraph.vertical,DysonContourArc.conjugate,
      intervalIntegral.integral_const,smul_eq_mul]
  have hOuterLength (T : ℝ) (hT : 0 ≤ T) :
      (∫ r in (-T)..T,‖(U T).velocity r‖)=∫ r in Icc (-T) T,‖deriv So r‖ := by
    cases outerReflection <;> simp only [U,c1DysonContourArc,DysonContourArc.conjugate,
      Bool.false_eq_true,if_false,if_true,Complex.norm_conj]
    all_goals rw [intervalIntegral.integral_of_le (by linarith only [hT]),←integral_Icc_eq_integral_Ioc]
  have hYPower (T : ℝ) : (1+Y T)^2 ≤ 4*(1+L T)^2 := by
    have hY0 : 0 ≤ Y T := abs_nonneg _
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Y T)
      (show 1+Y T ≤ 2*(1+L T) by dsimp only [L];linarith only []) 2
    exact h.trans_eq (by ring)
  have hRadius : ∀ᶠ T in atTop,0 ≤ X T ∧ X T ≤ (4*(C+1))*(1+L T)^2 := Eventually.of_forall fun T => by
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul_of_nonneg_left (hYPower T) (show 0 ≤ C+1 by linarith only [hC])
    exact h.trans_eq (by ring)
  have hOrder : ∀ᶠ T in atTop,-T ≤ T ∧ (0:ℝ) ≤ (Z T).im := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    exact ⟨by linarith only [hT],(hSeU _).le⟩
  have hVelocity : ∀ᶠ T in atTop,
      0 ≤ (∫ y in (0:ℝ)..(Z T).im,‖(V T).velocity y‖)*(∫ r in (-T)..T,‖(U T).velocity r‖) ∧
      (∫ y in (0:ℝ)..(Z T).im,‖(V T).velocity y‖)*(∫ r in (-T)..T,‖(U T).velocity r‖) ≤
        (4*(C+1))*(1+L T)^2 := by
    filter_upwards [hWindow] with T hT
    rcases hT with ⟨hT1,hH0,hH1,_,_,_,hMassBound⟩
    rw [hCapLength,hOuterLength T (zero_le_one.trans hT1)]
    have hMass0 : 0 ≤ ∫ r in Icc (-T) T,‖deriv So r‖ := integral_nonneg (fun _ => norm_nonneg _)
    refine ⟨mul_nonneg hH0 hMass0,?_⟩
    calc
      _ ≤ 1*(∫ r in Icc (-T) T,‖deriv So r‖) := mul_le_mul_of_nonneg_right hH1 hMass0
      _ ≤ C*(1+Y T)^2 := by simpa only [one_mul] using hMassBound
      _ ≤ (C+1)*(1+Y T)^2 := mul_le_mul_of_nonneg_right (by linarith only []) (sq_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hYPower T) (by linarith only [hC] : 0 ≤ C+1)).trans_eq (by ring)
  exact dyson_closing_strip_native_family_tendsto_zero (CW:=4*(C+1)) x ht hab hSource GA GB hBA hVA hMA hBB hVB hMB
    L X cR cL hL (fun T => -T) (fun T => T) (fun _ => 0) (fun T => (Z T).im) U V hOrder
      (show 0 ≤ 4*(C+1) by positivity) 2 2 hRadius (hVelocity.mono (fun T hT => by simpa only [mul_comm] using hT)) stripLeft

end
end AggarwalHuang
