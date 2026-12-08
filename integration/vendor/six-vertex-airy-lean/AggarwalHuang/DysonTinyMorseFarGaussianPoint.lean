import AggarwalHuang.DysonTinyMorsePointData
import AggarwalHuang.ReflectedMorseFarGaussianDomination
import AggarwalHuang.DysonMixedSteepGaussianRatio

/-! # Both original Gaussian colors have a tiny-Morse and far-phase envelope -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_tiny_morse_far_reflected_gaussian_pair_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ A P r p q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u₁ v₁*d^2= -(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u₁ v₁‖*r^2/2=(P^2)⁻¹)
    (hp : |p| ≤ r) (hq : (P^2)⁻¹ ≤ q) {z : ℂ} (hz : 0 < z.im)
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ))
    (hZHeight : Real.sqrt t/8*Real.exp (-4*q) ≤ z.im) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let w := dysonMorseRay G d p
    let d₁ := deriv (dysonMorseRay G d) p
    let d₂ := (deriv (finiteDysonPhase t b x) z)⁻¹
    let K (E : ℝ) (e f : Bool) := dysonConjugateIf e d₁*dysonConjugateIf f d₂*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e w)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f z))/
      (dysonConjugateIf e w-dysonConjugateIf f z)^2
    ∀ e f : Bool,
      r*‖K a e f‖ ≤ 160*(dysonNearFarLogConstant P)^2*halfExponentialQuarticPoleWeight q ∧
      r*‖K b e f‖ ≤ 160*(dysonNearFarLogConstant P)^2*halfExponentialQuarticPoleWeight q := by
  intro a b w d₁ d₂ K e f
  let β := ‖dysonSaddleHessian x u₁ v₁‖*p^2/2
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε : 0 < (P^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hP0)
  have hq0 : 0 < q := hε.trans_le hq
  obtain ⟨hβ,hβUpper,-,hw,hW⟩ := dyson_tiny_morse_descent_point_data x ht hv₁ hMass₁ k₁ hBand₁ hP
    G hG hSrc hTarget hd hDirection hr hScale hp
  have hβ0 : 0 ≤ β := hβ
  have hCut : (P^2)⁻¹ ≤ β+q := by linarith only [hq,hβ0]
  have hZ' : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(q:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
    exact hZ
  have hRat := dyson_mixed_steep_commonCap_reflected_gaussian_ratio_decay x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hβ hq0.le hCut hw hz hW hZ' e f
  have hPair := dyson_tiny_morse_far_ascent_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget hd hDirection hr hScale hp hq hz hZ hZHeight
  have hW' : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(((-1:ℝ)*β:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hW
  have hZ'' : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-(((-1:ℝ)*q:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ'
  have hGap := (dyson_mixed_steep_commonCap_sum_phase_gap x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hβ hq0.le hCut (by norm_num : |(-1:ℝ)|=1) hW' hZ'').1
  have hDist : 0 < ‖w-z‖ := by
    by_contra h
    have hZero : w=z := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_not_gt h) (norm_nonneg _)))
    rw [hZero,sub_self,norm_zero] at hGap
    linarith only [hGap,hβ,hq0]
  exact ⟨norm_reflected_morse_far_gaussian_pair_le hr.le hβ hq0 hw.le hz.le hDist hPair
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a) e f hRat.1,
    norm_reflected_morse_far_gaussian_pair_le hr.le hβ hq0 hw.le hz.le hDist hPair
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b) e f hRat.2⟩

end
end AggarwalHuang
