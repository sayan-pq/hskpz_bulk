import AggarwalHuang.DysonDampedGraphResiduePhaseKernel
import AggarwalHuang.DysonSmallPhaseUnsquaredPairIntegral

/-! # Genuine local integration of the exponentially damped graph--residue term -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem dyson_damped_graph_residue_small_phase_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ κ R Rgap P q₀ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hκ : 0 < κ) (hDir₁ : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hDir₂ : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (hR : 0 < R) (hR₁ : R ≤ v₁/6400) (hR₂ : R ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ R)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ q,0 < (Z q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (hq₀ : 0 ≤ q₀) (hqP₀ : q₀ ≤ (P^2)⁻¹)
    (hZ₀ : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q₀:ℂ))
    (hGap : 0 < Rgap)
    (hRealGap : ∀ p ∈ Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2),
      Rgap ≤ (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) p.1).re-z₀.re ∧
      Rgap ≤ (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2).re-z₀.re) :
    let F := dysonDampedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) z₀
    IntegrableOn F (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2),‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        20250*Real.pi*R/Rgap := by
  intro F
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let δ := (a-b)/t
  let C := (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re-
    (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re-δ*(a+b)/2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have hGauge : Real.exp C*Real.exp (δ*z₀.re) ≤ 3 :=
    dyson_small_phase_exponential_cut_gauge_le_three x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ hBand₁
      hP hN hT hInv ha hb hShift hq₀ hqP₀ hz₀ hZ₀
  have hMeas : Measurable F := measurable_dysonDampedGraphResiduePhaseKernel x t a b W Z _ _ z₀
  have hDom (p : ℝ × ℝ) (hp : p ∈ Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)) :
      ‖F p‖ ≤ (3*Real.pi/Rgap)*dysonSteepPhaseUnsquaredPair x t a b W Z
        (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p := by
    let w := positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) p.1
    let v := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2
    let A := finiteDysonPhase t a x w-((δ*(a+b)/2:ℝ):ℂ)
    let B := finiteDysonPhase t b x v
    have hWPhase : finiteDysonPhase t a x w=
        finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(p.1:ℂ) := by
      dsimp only [w]
      rw [positiveCurveExtension_of_pos W _ hp.1.1]
      exact hWP ⟨p.1,hp.1.1⟩
    have hVPhase : finiteDysonPhase t b x v=
        finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(p.2:ℂ) := by
      dsimp only [v]
      rw [positiveCurveExtension_of_pos Z _ hp.2.1]
      exact hZP ⟨p.2,hp.2.1⟩
    have hAB : (A-B).re=C-p.1-p.2 := by
      dsimp only [A,B,C]
      rw [hWPhase,hVPhase]
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
      ring
    have hPoint := norm_damped_phase_cut_le_unsquared_pair hp.1.1.le hp.2.1.le hδ hGap
      hz₀.le (hRealGap p hp).1 (hRealGap p hp).2 hGauge hAB
    let V := ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*‖(deriv (finiteDysonPhase t b x) v)⁻¹‖
    have hN : ‖F p‖=V*‖Complex.exp (A-B)*exponentialArmLogCut δ w v z₀/(w-v)^2‖ := by
      have hExp : finiteDysonPhase t a x w-finiteDysonPhase t b x v-((δ*(a+b)/2:ℝ):ℂ)=A-B := by
        dsimp only [A,B];ring
      change ‖(-(deriv (finiteDysonPhase t a x) w)⁻¹)*(deriv (finiteDysonPhase t b x) v)⁻¹*
        Complex.exp (finiteDysonPhase t a x w-finiteDysonPhase t b x v-((δ*(a+b)/2:ℝ):ℂ))*
        exponentialArmLogCut δ w v z₀/(w-v)^2‖=_
      rw [hExp]
      dsimp only [V]
      simp only [norm_div,norm_pow,norm_mul,norm_neg]
      ring
    rw [hN]
    have h := mul_le_mul_of_nonneg_left hPoint (by dsimp only [V];positivity : 0 ≤ V)
    exact h.trans_eq (by dsimp only [V,dysonSteepPhaseUnsquaredPair,w,v];ring)
  obtain ⟨hI,hB⟩ := dyson_small_phase_unsquared_pair_dom_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ (hBand₁.trans_lt (by norm_num)) (hBand₂.trans_lt (by norm_num))
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hκ hDir₁ hDir₂ hR hR₁ hR₂ hCenters
    W Z hWU hZU hWP hZP (by positivity : 0 ≤ 3*Real.pi/Rgap)
    hMeas.aestronglyMeasurable hDom
  exact ⟨hI,hB.trans_eq (by ring)⟩

end
end AggarwalHuang
