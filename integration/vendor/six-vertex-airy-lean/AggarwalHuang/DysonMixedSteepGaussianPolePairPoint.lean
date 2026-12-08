import AggarwalHuang.DysonMixedSteepGaussianRatio
import AggarwalHuang.ReflectedGaussianPolePairDomination
import AggarwalHuang.DysonMixedSteepPolePairProvedGeometry

/-! # Source-derived reflected Gaussian pole-pair bounds on actual phase curves -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_mixed_steep_reflected_gaussian_pole_pair_point_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (q r : Ioi (0:ℝ)) (hCut : (P^2)⁻¹ ≤ q.val+r.val) (e f : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let d₁ := (deriv (finiteDysonPhase t a x) (W q))⁻¹
    let d₂ := (deriv (finiteDysonPhase t b x) (Z r))⁻¹
    let K (E : ℝ) := dysonConjugateIf e d₁*dysonConjugateIf f d₂*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e (W q))/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f (Z r)))/
      (dysonConjugateIf e (W q)-dysonConjugateIf f (Z r))^2
    ‖K a‖ ≤ 1000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight q.val*
      halfExponentialQuarticPoleWeight r.val ∧
    ‖K b‖ ≤ 1000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight q.val*
      halfExponentialQuarticPoleWeight r.val := by
  intro a b d₁ d₂ K
  let C := dysonNearFarLogConstant P
  have hP1 : 1 ≤ P := (by norm_num : (1:ℝ) ≤ 2).trans hP
  have hW (q : Ioi (0:ℝ)) : finiteDysonPhase t a x (W q)=
      dysonCriticalPhase x ht a-(q.val:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact hWPhase q
  have hZ (r : Ioi (0:ℝ)) : finiteDysonPhase t b x (Z r)=
      dysonCriticalPhase x ht b+(r.val:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
    exact hZPhase r
  have hWP : finiteDysonPhase t a x (W q)=dysonCriticalPhase x ht a+(((-1:ℝ)*q.val:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hW q
  have hZP : finiteDysonPhase t b x (Z r)=dysonCriticalPhase x ht b-(((-1:ℝ)*r.val:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ r
  have hWHeight := dyson_band_global_steep_branch_height_lower_bound x ht hv₁ hMass₁ k₁
    (hBand₁.trans (by norm_num)) (Or.inr rfl) W hWUpper
      (fun q => by simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,sub_eq_add_neg] using hWPhase q)
      hWEndpoint q
  have hZHeight := dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂
    (hBand₂.trans (by norm_num)) (Or.inl rfl) Z hZUpper
      (fun r => by simpa only [Complex.ofReal_one,mul_one] using hZPhase r) hZEndpoint r
  have hGeo := dyson_mixed_steep_commonCap_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift q.prop.le r.prop.le hCut
    (by norm_num : |(-1:ℝ)|=1) hWP hZP hWHeight hZHeight
  have hPair := dyson_mixed_steep_pole_pair_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ q.prop r.prop
    (hWUpper q) (hZUpper r) hBand₁ hBand₂ (hWPhase q) (hZPhase r) hGeo.1
      (by simpa only [norm_sub_rev] using hGeo.2.1)
  have hLog : |Real.log (‖W q-star (Z r)‖/‖W q-Z r‖)| ≤ C+11*(q.val+r.val) := by
    have h := hGeo.2.2.2.2
    dsimp only [C,dysonNearFarLogConstant]
    linarith only [h]
  have hRatio := dyson_mixed_steep_commonCap_reflected_gaussian_ratio_decay x ht hv₁ hv₂ hMass₁ hMass₂
    rfl rfl hP1 hN hT hInv hA hAP hX ha hb hShift q.prop.le r.prop.le hCut
      (hWUpper q) (hZUpper r) (hW q) (hZ r) e f
  obtain ⟨hC,hCB⟩ := dysonNearFarLogConstant_bounds hP
  have hC0 : 0 ≤ C := by change 0 ≤ dysonNearFarLogConstant P;linarith only [hC]
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hBudget : 128*C^2 ≤ 1000000000000*(Real.log P)^2 := by
    have hSq := (sq_le_sq₀ hC0 (by positivity : 0 ≤ 10000*Real.log P)).mpr hCB
    change C^2 ≤ _ at hSq
    nlinarith only [hSq,sq_nonneg (Real.log P)]
  have hBound (E : ℝ) (hRat :
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e (W q))/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f (Z r))‖ ≤
          Real.exp (-(q.val+r.val)/2)) :
      ‖K E‖ ≤ 1000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight q.val*
        halfExponentialQuarticPoleWeight r.val := by
    have h := norm_reflected_gaussian_pole_pair_le_half_quartic q.prop r.prop hC
      (hWUpper q).le (hZUpper r).le hGeo.2.2.1 hPair hLog
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) e f hRat
    exact h.trans (by
      have hScaled := mul_le_mul_of_nonneg_right hBudget
        (mul_nonneg (halfExponentialQuarticPoleWeight_nonneg q.prop.le)
          (halfExponentialQuarticPoleWeight_nonneg r.prop.le))
      simpa only [mul_assoc] using hScaled)
  exact ⟨hBound a hRatio.1,hBound b hRatio.2⟩

end
end AggarwalHuang
