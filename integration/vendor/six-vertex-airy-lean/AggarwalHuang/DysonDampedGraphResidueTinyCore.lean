import AggarwalHuang.DysonDampedGraphResidueSmallPhase
import AggarwalHuang.DysonTinyPhaseLeftEndpointGap

/-! # A true fixed left endpoint gives a universal damped graph--residue tiny-core bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem dyson_damped_graph_residue_tiny_phase_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ κ R P q₀ : ℝ}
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
    (hWindowCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hLeft : z₀.re ≤ u₁-dysonResidueRadialCutoff x u₁ v₁ P/4)
    (hBudget : κ*R^2/2 ≤ (P^2)⁻¹/1000) :
    let F := dysonDampedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) z₀
    IntegrableOn F (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2),‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        202500*Real.pi := by
  intro F
  let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < r₁ at hr₁
  change ‖dysonSaddleHessian x u₁ v₁‖*r₁^2/2=(P^2)⁻¹ at hScale₁
  have hκEq : ‖dysonSaddleHessian x u₁ v₁‖=κ := by
    have h := congrArg norm hDir₁
    simpa only [norm_mul,norm_pow,hd,one_pow,mul_one,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hκ] using h
  have hScale : κ*r₁^2/2=(P^2)⁻¹ := by rw [←hκEq];exact hScale₁
  have hREps : κ*R^2/2 ≤ (P^2)⁻¹ := hBudget.trans
    (div_le_self (inv_nonneg.mpr (sq_nonneg P)) (by norm_num : (1:ℝ) ≤ 1000))
  have hRSq : R^2 ≤ r₁^2 := by
    apply (mul_le_mul_iff_left₀ hκ).mp
    linarith only [hREps,hScale]
  have hRr : R ≤ r₁ := (sq_le_sq₀ hR.le hr₁.le).mp hRSq
  have hRealGap : ∀ p ∈ Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2),
      r₁/10 ≤ (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) p.1).re-z₀.re ∧
      r₁/10 ≤ (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2).re-z₀.re := by
    intro p hp
    rw [positiveCurveExtension_of_pos W _ hp.1.1,positiveCurveExtension_of_pos Z _ hp.2.1]
    constructor
    · apply dyson_tiny_phase_real_gap_of_left_endpoint x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁
        hBand₁ hBand₁ hP hInv
        (by simp only [sub_self,abs_zero];positivity)
        (by simp only [sub_self,norm_zero,abs_zero,mul_zero,le_refl]) hLeft
        (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) hp.1.1.le (hp.1.2.le.trans hBudget) (hWU ⟨p.1,hp.1.1⟩)
      rw [hWP]
      push_cast
      ring
    · apply dyson_tiny_phase_real_gap_of_left_endpoint x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
        hBand₁ hBand₂ hP hInv hShift hWindowCenters hLeft
        (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hp.2.1.le (hp.2.2.le.trans hBudget) (hZU ⟨p.2,hp.2.1⟩)
      simpa only [Complex.ofReal_one,mul_one] using hZP ⟨p.2,hp.2.1⟩
  obtain ⟨hI,hB⟩ := dyson_damped_graph_residue_small_phase_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
    hd hNear he hκ hDir₁ hDir₂ hR hR₁ hR₂ hCenters W Z hWU hZU hWP hZP
    hP hN hT hInv ha hb hShift hOrder hz₀ hq₀ hqP₀ hZ₀ (by positivity : 0 < r₁/10) hRealGap
  refine ⟨hI,hB.trans ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < r₁/10)).mpr
  have h := mul_le_mul_of_nonneg_left hRr (by positivity : 0 ≤ 20250*Real.pi)
  nlinarith only [h]

end
end AggarwalHuang
