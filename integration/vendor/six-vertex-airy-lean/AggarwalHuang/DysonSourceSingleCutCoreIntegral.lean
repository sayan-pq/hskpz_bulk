import AggarwalHuang.DysonSingleCutNativeMorseArmIntegral
import AggarwalHuang.DysonResidueProjectionScale
import AggarwalHuang.DysonGeneralSaddleDirections

/-! # Source-determined single-cut core integral without a chart or direction input -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_source_single_cut_core_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P A : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (G : VerticalGraph)
    (hG : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S₁ S₂ : ℝ → ℂ) (hS₂ : Continuous S₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hA : 0 ≤ A) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T)
    (hOwnBox : ∀ p ∈ T,|p.1| ≤ dysonResidueRadialCutoff x u₁ v₁ P)
    (hCore₁ : ∀ p ∈ T,‖dysonSaddleHessian x u₁ v₁‖*p.1^2/2 ≤ (P^2)⁻¹)
    (hCore₂ : ∀ p ∈ T,‖dysonSaddleHessian x u₂ v₂‖*p.2^2/2 ≤ (P^2)⁻¹)
    (hJump : ∀ p ∈ T, ((G.path (S₁ p.1).im).re < (S₁ p.1).re) ≠
      ((G.path (S₂ p.2).im).re < (S₂ p.2).re))
    {F : ℝ × ℝ → ℂ} (hM : Measurable F)
    (hDom : ∀ p ∈ T,‖F p‖ ≤ A/‖S₁ p.1-S₂ p.2‖) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        20000*A*dysonResidueRadialCutoff x u₂ v₂ P := by
  let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
  let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
  let ρ := 2*max r₁ r₂
  obtain ⟨hρ,hCenter,hρ₁,hρ₂,-,hρR₂⟩ := dyson_residue_common_projection_scale x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  change 0 < ρ at hρ
  change ρ ≤ 4*r₂ at hρR₂
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₁,-⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  change ‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2=(P^2)⁻¹ at hScale₂
  have hκ : 0 < ‖dysonSaddleHessian x u₂ v₂‖ :=
    (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hrRho₁ : r₁ ≤ ρ := by
    have h := le_max_left r₁ r₂
    have hPos : 0 < max r₁ r₂ := hr₁.trans_le h
    dsimp only [ρ]; linarith only [h,hPos]
  have hrRho₂ : r₂ ≤ ρ := by
    have h := le_max_right r₁ r₂
    have hPos : 0 < max r₁ r₂ := hr₂.trans_le h
    dsimp only [ρ]; linarith only [h,hPos]
  have hBudget : (P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₂ v₂‖*ρ^2/2 := by
    rw [←hScale₂]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hr₂.le hρ.le).mpr hrRho₂) hκ.le) (by norm_num)
  obtain ⟨G₂,hG₂,hSrc₂,hTarget₂,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₂ hMass₂
  obtain ⟨b,e,-,he,-,hAsc,-⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u₂ v₂)
  obtain ⟨hI,hB⟩ := dyson_single_cut_native_morse_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ hBand₁ hP k₂ hBand₂ G hG S₁ S₂ hS₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂
    G₂ hG₂ hSrc₂ hTarget₂ (d:=e) he (by simp only [sub_self,norm_zero];norm_num)
    (by rw [he];norm_num) hρ hρ₁ hρ₂ hCenter hκ hAsc hBudget hA hT
    (fun p hp => (hOwnBox p hp).trans hrRho₁) hCore₁ hCore₂ hJump hM hDom
  refine ⟨hI,hB.trans ?_⟩
  change 5000*A*ρ ≤ 20000*A*r₂
  have h := mul_le_mul_of_nonneg_left hρR₂ (by positivity : 0 ≤ 5000*A)
  exact h.trans_eq (by ring)

end
end AggarwalHuang
