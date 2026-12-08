import AggarwalHuang.ClosingStripNativeCoordinates
import AggarwalHuang.IndicatorNativeProductTransfer

/-! # Second-variable close caps in common height/radial native coordinates -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem closing_strip_core_cap_indicator_swap_eq
    (H : ℂ → ℂ → ℂ) (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    (U h T L : ℝ) (e f left : Bool)
    (hSide : if left then U ≤ -L else L ≤ U) :
    let C := if e then ((VerticalGraph.vertical U).arc 0 h).conjugate else (VerticalGraph.vertical U).arc 0 h
    let A := if f then (c1DysonContourArc S hD hDC (-T) T).conjugate else c1DysonContourArc S hD hDC (-T) T
    let R := realClosingStrip left L
    let K := (R ×ˢ R).indicator (fun z : ℂ × ℂ => H z.1 z.2)
    (fun p : ℝ × ℝ => ((Icc (-T) T) ×ˢ (Icc 0 h)).indicator
      (fun q : ℝ × ℝ => A.velocity q.1*C.velocity q.2*K (A.path q.1,C.path q.2)) p.swap)=
      ((Icc 0 h) ×ˢ (closingNativeOuterRegion S T left L)).indicator
        (fun p : ℝ × ℝ => dysonConjugateIf e I*dysonConjugateIf f (deriv S p.2)*
          H (dysonConjugateIf f (S p.2)) (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I))) := by
  intro C A R K
  have hCap (y : ℝ) : C.path y ∈ R := by
    cases left <;> cases e <;>
      simpa only [C,R,realClosingStrip,DysonContourArc.conjugate,VerticalGraph.arc,VerticalGraph.vertical,
        verticalLinePoint_re,Complex.conj_re,Bool.false_eq_true,if_false,if_true,mem_setOf_eq] using hSide
  have hOuter (r : ℝ) : A.path r ∈ R ↔ S r ∈ R := by
    cases left <;> cases f <;> rfl
  have hCapPath (y : ℝ) : C.path y=dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I) := by cases e <;> rfl
  have hCapVelocity (y : ℝ) : C.velocity y=dysonConjugateIf e I := by cases e <;> rfl
  have hOuterPath (r : ℝ) : A.path r=dysonConjugateIf f (S r) := by cases f <;> rfl
  have hOuterVelocity (r : ℝ) : A.velocity r=dysonConjugateIf f (deriv S r) := by cases f <;> rfl
  funext p
  have hRect : (p.2,p.1) ∈ (Icc (-T) T) ×ˢ (Icc 0 h) ↔
      p.1 ∈ Icc 0 h ∧ p.2 ∈ Icc (-T) T := and_comm
  have hRegion : p ∈ (Icc 0 h) ×ˢ closingNativeOuterRegion S T left L ↔
      p.1 ∈ Icc 0 h ∧ p.2 ∈ Icc (-T) T ∧ S p.2 ∈ R := Iff.rfl
  have hPair : (A.path p.2,C.path p.1) ∈ R ×ˢ R ↔ S p.2 ∈ R := by
    change A.path p.2 ∈ R ∧ C.path p.1 ∈ R ↔ _
    simp only [hCap,hOuter,and_true]
  by_cases h₁ : p.1 ∈ Icc 0 h <;> by_cases h₂ : p.2 ∈ Icc (-T) T <;> by_cases h₃ : S p.2 ∈ R
  all_goals simp only [K,Set.indicator,Prod.swap,hRect,hRegion,hPair,h₁,h₂,h₃,
    and_true,and_false,if_true,if_false,mul_zero]
  all_goals simp only [hCapPath,hCapVelocity,hOuterPath,hOuterVelocity]
  all_goals ring

theorem dyson_actual_close_second_cap_native_region_tendsto_zero {m : ℕ}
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
      ∀ r : ℝ,|r| ≤ T → cL T < (So r).re ∧ (So r).re ≤ cR T)
    (hCapSide : ∀ᶠ T in atTop,if stripLeft then
      (Se (if endpointLeft then -T else T)).re ≤ 0
      else 0 ≤ (Se (if endpointLeft then -T else T)).re) :
    let Z := fun T => Se (if endpointLeft then -T else T)
    let Y := fun T => |(Z T).re|
    let J := fun T => closingNativeOuterRegion So T stripLeft (Y T/2)
    let μ := fun T => (volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (J T))
    let B := fun T => dysonCombinedSecondVerticalCapKernel x GA GB t a b (cR T) (cL T) (Z T).re So capReflection outerReflection
    (∀ᶠ T in atTop,Integrable (B T) (μ T)) ∧
    Tendsto (fun T => ∫ p,‖B T p‖ ∂μ T) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ p,B T p ∂μ T) atTop (𝓝 0) := by
  intro Z Y J μ B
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
  let Fs := fun T => fun p : ℝ×ℝ => F T p.swap
  have hSrc := dyson_actual_second_close_cap_piece_tendsto_zero x ht hab hve hvo hMass hA hSource
    GA GB hBA hVA hMA hBB hVB hMB Se hSe hSeU hSeP So hSoD hSoDC hSo0 hSoU hSoP
    cR cL endpointLeft capReflection outerReflection stripLeft hCuts
  have hSI : ∀ᶠ T in atTop,Integrable (Fs T) (volume.prod volume) := hSrc.1.mono fun T h => h.swap
  have hSM : Tendsto (fun T => ∫ p,‖Fs T p‖ ∂volume.prod volume) atTop (𝓝 0) := by
    apply hSrc.2.1.congr'
    exact Eventually.of_forall fun T => (integral_prod_swap (fun p => ‖F T p‖)).symm
  have hEq : ∀ᶠ T in atTop,Fs T=((Icc 0 (Z T).im) ×ˢ J T).indicator (B T) := by
    filter_upwards [hCapSide] with T hT
    have hSide : if stripLeft then (Z T).re ≤ -(Y T/2) else Y T/2 ≤ (Z T).re := by
      cases stripLeft
      · change 0 ≤ (Z T).re at hT
        change |(Z T).re|/2 ≤ (Z T).re
        rw [abs_of_nonneg hT]
        linarith only [hT]
      · change (Z T).re ≤ 0 at hT
        change (Z T).re ≤ -(|(Z T).re|/2)
        rw [abs_of_nonpos hT]
        linarith only [hT]
    exact closing_strip_core_cap_indicator_swap_eq
      (fun w z => dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T) w z)
      So hSoD hSoDC (Z T).re (Z T).im T (Y T/2) capReflection outerReflection stripLeft hSide
  have hJ (T : ℝ) : MeasurableSet (J T) := measurableSet_closingNativeOuterRegion So hSoD.continuous T stripLeft (Y T/2)
  have hData : ∀ᶠ T in atTop,Integrable (B T) (μ T) ∧
      (∫ p,‖B T p‖ ∂μ T)=∫ p,‖Fs T p‖ ∂volume.prod volume := by
    filter_upwards [hSI,hEq] with T hI hE
    have h := native_product_integrable_and_norm_eq_indicator measurableSet_Icc (hJ T) (B T)
      (by rwa [←hE])
    exact ⟨h.1,h.2.trans (by rw [←hE])⟩
  have hMass : Tendsto (fun T => ∫ p,‖B T p‖ ∂μ T) atTop (𝓝 0) := by
    apply hSM.congr'
    exact hData.mono fun _ h => h.2.symm
  exact ⟨hData.mono fun _ h => h.1,hMass,
    squeeze_zero_norm' (Eventually.of_forall fun T => norm_integral_le_integral_norm (B T)) hMass⟩

end
end AggarwalHuang
