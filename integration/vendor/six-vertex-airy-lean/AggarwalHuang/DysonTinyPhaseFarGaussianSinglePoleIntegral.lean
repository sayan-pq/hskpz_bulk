import AggarwalHuang.DysonTinyMorseFarGaussianSinglePoleIntegral
import AggarwalHuang.DysonBandPhaseBranchMorseCoordinate
import AggarwalHuang.DysonMorseRayPhaseJacobian
import AggarwalHuang.QuadraticPhasePairTransfer

/-! # Actual tiny descent phases and the full far-ascent Gaussian strip -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem dyson_tiny_phase_far_gaussian_singlePole_integrable_integral_norm_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ A P r : ℝ}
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


    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let T := Ioo 0 ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹)
    ∀ E : ℝ,E=a ∨ E=b → ∀ e f : Bool,
      IntegrableOn (dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f) T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f p‖ ∂((volume : Measure ℝ).prod volume)) ≤
          (10^25:ℝ)*(2*dysonMixedSourceRadius x ht a b A+2)*(Real.log P)^4 := by
  intro a b T E hE e f
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let Q := (P^2)⁻¹
  let F := dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂) e f
  let K := morseColoredGaussianSinglePolePairKernel x t b E (dysonMorseRay G d) Z
    (stieltjesSpectralPoint u₂ v₂) e f
  have hP0 : 0 < P := by linarith only [hP]
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hDirection' : dysonSaddleHessian x u₁ v₁*d^2=(((-1:ℝ)*κ:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg] using hDirection
  obtain ⟨-,-,hSmall,-,-⟩ := dyson_tiny_morse_descent_point_data x ht hv₁ hMass₁ k₁ hBand₁ hP
    G hG hSrc hTarget hd hDirection hr hScale (show |(0:ℝ)| ≤ r by simpa only [abs_zero] using hr.le)
  have hWPhase' (q : Ioi (0:ℝ)) : finiteDysonPhase t a x (W q)=
      finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)*(((-1:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,sub_eq_add_neg] using hWPhase q
  obtain ⟨ε,hε,hRay⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁
    (hBand₁.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1)
    hG hSrc hTarget hκ hDirection' hdU hr.le hSmall hQ hScale.ge W hWUpper hWPhase'
  have hPhaseBound (p : ℝ) (hp : p ∈ Icc (-r) r) : κ*p^2/2 ≤ Q := by
    have hSq := (sq_le_sq₀ (abs_nonneg p) hr.le).mpr (abs_le.mpr hp)
    rw [sq_abs] at hSq
    have hMul := mul_le_mul_of_nonneg_left hSq hκ.le
    nlinarith only [hMul,hScale]
  have hNonzero (e₀ : Bool) (p : ℝ) (hp : p ∈ morseSignedOpenInterval r e₀) : p ≠ 0 := by
    cases e₀
    · change p ∈ Ioo (-r) 0 at hp
      exact hp.2.ne
    · change p ∈ Ioo 0 r at hp
      exact hp.1.ne'
  have hChoice : ∃ e₀ : Bool,∀ (p : ℝ) (hp : p ∈ morseSignedOpenInterval r e₀),
      W ⟨κ*p^2/2,show 0 < κ*p^2/2 by have := hNonzero e₀ p hp;positivity⟩=dysonMorseRay G d p := by
    rcases hε with rfl|rfl
    · refine ⟨true,?_⟩
      intro p hp
      change p ∈ Ioo 0 r at hp
      have hBox : p ∈ Icc (-r) r := ⟨by linarith only [hp.1,hr],hp.2.le⟩
      simpa only [one_mul] using hRay p hp.1 (hPhaseBound p hBox)
    · refine ⟨false,?_⟩
      intro p hp
      change p ∈ Ioo (-r) 0 at hp
      have hBox : -p ∈ Icc (-r) r := ⟨by linarith only [hp.2,hr],by linarith only [hp.1]⟩
      simpa only [neg_sq,neg_one_mul,neg_neg] using hRay (-p) (neg_pos.mpr hp.2) (hPhaseBound (-p) hBox)
  obtain ⟨e₀,hAgree⟩ := hChoice
  have hPhysical := dyson_tiny_morse_far_gaussian_singlePole_integrable_integral_norm_le x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget hd hDirection hr hScale
    Z hZUpper hZPhase hZEndpoint E hE e f
  have hFM : Measurable F := measurable_dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z _ _ e f
  have hJacMeas : AEStronglyMeasurable (fun p : ℝ×ℝ => |κ*p.1| •
      F (dysonRadialPhaseParameter κ p.1,p.2))
      (((volume : Measure ℝ).prod volume).restrict (morseSignedOpenInterval r e₀ ×ˢ Ioi Q)) := by
    apply Measurable.aestronglyMeasurable
    have hMap : Measurable (fun p : ℝ×ℝ => (dysonRadialPhaseParameter κ p.1,p.2)) := by
      unfold dysonRadialPhaseParameter
      fun_prop
    exact (by fun_prop : Measurable (fun p : ℝ×ℝ => |κ*p.1|)).smul (hFM.comp hMap)
  have hDom (p : ℝ×ℝ) (hp : p ∈ morseSignedOpenInterval r e₀ ×ˢ Ioi Q) :
      ‖|κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2)‖ ≤ ‖K p‖ := by
    have hpBox := morseSignedOpenInterval_subset_Icc hr.le e₀ hp.1
    have hpNe : p.1 ≠ 0 := hNonzero e₀ p.1 hp.1
    have hqLocal : 0 < κ*p.1^2/2 := by positivity
    have hWPoint : positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) (κ*p.1^2/2)=
        dysonMorseRay G d p.1 := by
      rw [positiveCurveExtension_of_pos W _ hqLocal]
      exact hAgree p.1 hp.1
    have hVelocity := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget
      hdU hSmall (abs_le.mpr hpBox) hκ (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) hDirection' hpNe
    have hEq : ‖|κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2)‖=‖K p‖ := by
      dsimp only [F,K,dysonColoredGaussianSinglePolePairPhaseKernel,morseColoredGaussianSinglePolePairKernel,dysonRadialPhaseParameter]
      rw [hWPoint]
      simp only [norm_smul,Real.norm_eq_abs,abs_abs,norm_mul,norm_div,norm_dysonConjugateIf]
      rw [hVelocity]
      simp only [abs_mul,abs_of_pos hκ]
      ring
    exact hEq.le
  obtain ⟨hI,hB⟩ := quadraticPhase_pair_image_integrable_norm_le hκ hr e₀ measurableSet_Ioi F K
    hPhysical.1 hPhysical.2 hJacMeas hDom
  rw [hScale] at hI hB
  exact ⟨hI,hB⟩

end
end AggarwalHuang
