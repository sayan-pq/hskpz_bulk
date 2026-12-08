import AggarwalHuang.SelectedNativePoleProductIntegrable
import AggarwalHuang.SelectedPoleProductFubini
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Exact finite native Fubini identities for the selected ordinary/reflected pole pair -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem selectedNativePoleProductKernel_integrable
    {a b d e δ σ : ℝ} (hde : d ≤ e)
    (G : VerticalGraph) (X c : ℝ → ℂ) (γ : DysonContourArc d e)
    (hX : ContinuousOn X (Icc a b)) (hcI : IntegrableOn c (Icc a b) volume)
    (hXU : ∀ r ∈ Icc a b,0 < (X r).im) (hZU : ∀ s ∈ Icc d e,0 ≤ (γ.path s).im)
    (left reflect : Bool)
    (hFar : ∀ s ∈ Icc d e,if left then (γ.path s).re < (G.path (γ.path s).im).re else (G.path (γ.path s).im).re < (γ.path s).re)
    (hCore : ∀ r ∈ Icc a b,c r ≠ 0 →
      if left then (G.path (X r).im).re ≤ (X r).re else (X r).re ≤ (G.path (X r).im).re) :
    IntegrableOn (selectedPoleProductKernel δ σ X γ.path γ.velocity c reflect)
      (Icc a b ×ˢ Icc d e) ((volume : Measure ℝ).prod volume) := by
  have hVI : IntegrableOn γ.velocity (Icc d e) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hde enorm_ne_top).mp γ.intervalIntegrable_velocity
  exact selected_native_exponential_pole_product_integrable G X γ.path γ.velocity c hX
    γ.continuousOn_path hcI hVI hXU hZU left reflect hFar hCore

theorem selectedNativePoleProductKernel_inner_integral_eq_arc
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b)
    (X c : ℝ → ℂ) (δ σ : ℝ) (reflect : Bool) (r : ℝ) :
    (∫ s in Icc a b,selectedPoleProductKernel δ σ X γ.path γ.velocity c reflect (r,s))=
      poleStripReflection reflect (c r)*γ.integral (fun z =>
        Complex.exp (-((δ*σ:ℝ):ℂ)*(z-poleStripReflection reflect (X r)))/(z-poleStripReflection reflect (X r))^2) := by
  unfold DysonContourArc.integral
  rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    dsimp only [selectedPoleProductKernel]
    ring

theorem selectedNativePoleProductKernel_real_product_integral_eq_native_core_arc
    {a b d e δ σ : ℝ} (hde : d ≤ e) (γ : DysonContourArc d e)
    (X c : ℝ → ℂ)
    (hI₀ : IntegrableOn (selectedPoleProductKernel δ σ X γ.path γ.velocity c false)
      (Icc a b ×ˢ Icc d e) ((volume : Measure ℝ).prod volume))
    (hI₁ : IntegrableOn (selectedPoleProductKernel δ σ X γ.path γ.velocity c true)
      (Icc a b ×ˢ Icc d e) ((volume : Measure ℝ).prod volume)) :
    let A := fun r =>
      (c r*γ.integral (fun z =>
          Complex.exp (-((δ*σ:ℝ):ℂ)*(z-X r))/(z-X r)^2)-
        conj (c r)*γ.integral (fun z =>
          Complex.exp (-((δ*σ:ℝ):ℂ)*(z-conj (X r)))/(z-conj (X r))^2)).re
    IntegrableOn A (Icc a b) volume ∧
      (∫ p in Icc a b ×ˢ Icc d e,
        selectedPoleProductKernel δ σ X γ.path γ.velocity c false p-
          selectedPoleProductKernel δ σ X γ.path γ.velocity c true p ∂((volume : Measure ℝ).prod volume)).re=
      ∫ r in Icc a b,A r := by
  intro A
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure ℝ).restrict (Icc d e)
  let K₀ := selectedPoleProductKernel δ σ X γ.path γ.velocity c false
  let K₁ := selectedPoleProductKernel δ σ X γ.path γ.velocity c true
  have hJ₀ : Integrable K₀ (μ.prod ν) := by
    simpa only [K₀,μ,ν,Measure.prod_restrict,IntegrableOn] using hI₀
  have hJ₁ : Integrable K₁ (μ.prod ν) := by
    simpa only [K₁,μ,ν,Measure.prod_restrict,IntegrableOn] using hI₁
  have hJ := hJ₀.sub hJ₁
  have hPoint : (fun r => (∫ s,K₀ (r,s)-K₁ (r,s) ∂ν).re) =ᵐ[μ] A := by
    filter_upwards [hJ₀.prod_right_ae,hJ₁.prod_right_ae] with r h₀ h₁
    rw [integral_sub h₀ h₁]
    change ((∫ s in Icc d e,selectedPoleProductKernel δ σ X γ.path γ.velocity c false (r,s))-
      (∫ s in Icc d e,selectedPoleProductKernel δ σ X γ.path γ.velocity c true (r,s))).re=A r
    rw [selectedNativePoleProductKernel_inner_integral_eq_arc hde γ X c δ σ false r,
      selectedNativePoleProductKernel_inner_integral_eq_arc hde γ X c δ σ true r]
    simp only [poleStripReflection,Bool.false_eq_true,↓reduceIte,A]
  have hOuter := Complex.reCLM.integrable_comp hJ.integral_prod_left
  have hAI : Integrable A μ := hOuter.congr hPoint
  refine ⟨hAI,?_⟩
  change (∫ p,K₀ p-K₁ p ∂((volume : Measure ℝ).prod volume).restrict (Icc a b ×ˢ Icc d e)).re=∫ r,A r ∂μ
  rw [show ((volume : Measure ℝ).prod volume).restrict (Icc a b ×ˢ Icc d e)=μ.prod ν by
    simp only [μ,ν,Measure.prod_restrict]]
  change (∫ p,(K₀-K₁) p ∂μ.prod ν).re=∫ r,A r ∂μ
  rw [integral_prod _ hJ]
  calc
    _ = ∫ r,(∫ s,(K₀-K₁) (r,s) ∂ν).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hJ.integral_prod_left).symm
    _ = _ := integral_congr_ae hPoint

end
end AggarwalHuang
