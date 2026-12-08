import AggarwalHuang.DysonTinyMorseFarGaussianIntegral
import AggarwalHuang.DysonBandPhaseBranchMorseCoordinate
import AggarwalHuang.DysonMorseRayPhaseJacobian
import AggarwalHuang.QuadraticPhaseSliceBound

/-! # Actual tiny descent phases and the full far-ascent Gaussian strip -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem dyson_tiny_phase_far_gaussian_slice_integrable_integral_norm_le {m : ℕ} (x : Fin (m+1) → ℝ)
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
      (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (rFar : ℝ) (hFar : (P^2)⁻¹ < rFar) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ E : ℝ,E=a ∨ E=b → ∀ e f : Bool,
      IntegrableOn (fun q => dysonColoredGaussianPairPhaseKernel x t a b E W Z
        (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f (q,rFar))
        (Ioo 0 ((P^2)⁻¹)) volume ∧
      (∫ q in Ioo 0 ((P^2)⁻¹),‖dysonColoredGaussianPairPhaseKernel x t a b E W Z
        (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f (q,rFar)‖) ≤
          320*(dysonNearFarLogConstant P)^2*halfExponentialQuarticPoleWeight rFar := by
  intro a b E hE e f
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let Q := (P^2)⁻¹
  let F (q : ℝ) := dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂) e f (q,rFar)
  let K := morseColoredGaussianPairKernel x t b E (dysonMorseRay G d) Z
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
  let c := 160*(dysonNearFarLogConstant P)^2*halfExponentialQuarticPoleWeight rFar/r
  have hFar0 : 0 < rFar := hQ.trans hFar
  let qFar : Ioi (0:ℝ) := ⟨rFar,hFar0⟩
  have hHeight : Real.sqrt t/8*Real.exp (-4*rFar) ≤ (Z qFar).im := by
    have hPhase' (s : Ioi (0:ℝ)) : finiteDysonPhase t b x (Z s)=
        finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(s.val:ℂ)*((1:ℝ):ℂ) := by
      simpa only [Complex.ofReal_one,mul_one] using hZPhase s
    have h := dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂
      (hBand₂.trans (by norm_num : (1/4:ℝ) ≤ 1/2)) (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1)
      Z hZUpper hPhase' hZEndpoint qFar
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] : Real.sqrt t/8 ≤ Real.sqrt t/4)
      (Real.exp_nonneg _)).trans h
  have hFM : Measurable F := (measurable_dysonColoredGaussianPairPhaseKernel x t a b E W Z _ _ e f).comp
    (measurable_id.prodMk measurable_const)
  have hJacMeas : AEStronglyMeasurable (fun p : ℝ => |κ*p| • F (dysonRadialPhaseParameter κ p))
      (volume.restrict (morseSignedOpenInterval r e₀)) := by
    apply Measurable.aestronglyMeasurable
    have hMap : Measurable (dysonRadialPhaseParameter κ) := by unfold dysonRadialPhaseParameter;fun_prop
    exact (by fun_prop : Measurable (fun p : ℝ => |κ*p|)).smul (hFM.comp hMap)
  have hDom (p : ℝ) (hp : p ∈ morseSignedOpenInterval r e₀) :
      ‖|κ*p| • F (dysonRadialPhaseParameter κ p)‖ ≤ c := by
    have hpBox := morseSignedOpenInterval_subset_Icc hr.le e₀ hp
    have hpNe : p ≠ 0 := hNonzero e₀ p hp
    have hqLocal : 0 < κ*p^2/2 := by positivity
    have hWPoint : positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) (κ*p^2/2)=
        dysonMorseRay G d p := by
      rw [positiveCurveExtension_of_pos W _ hqLocal]
      exact hAgree p hp
    have hVelocity := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget
      hdU hSmall (abs_le.mpr hpBox) hκ (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) hDirection' hpNe
    have hEq : ‖|κ*p| • F (dysonRadialPhaseParameter κ p)‖=‖K (p,rFar)‖ := by
      dsimp only [F,K,dysonColoredGaussianPairPhaseKernel,morseColoredGaussianPairKernel,dysonRadialPhaseParameter]
      rw [hWPoint]
      simp only [norm_smul,Real.norm_eq_abs,abs_abs,norm_mul,norm_div,norm_pow,norm_dysonConjugateIf]
      rw [hVelocity]
      simp only [abs_mul,abs_of_pos hκ]
      ring
    rw [hEq]
    have hBare := dyson_tiny_morse_far_reflected_gaussian_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget hd hDirection hr hScale
      (abs_le.mpr hpBox) hFar.le (hZUpper qFar) (hZPhase qFar) hHeight e f
    have hK : r*‖K (p,rFar)‖ ≤ 160*(dysonNearFarLogConstant P)^2*halfExponentialQuarticPoleWeight rFar := by
      dsimp only [K,morseColoredGaussianPairKernel]
      rw [positiveCurveExtension_of_pos Z _ hFar0]
      rcases hE with rfl|rfl
      · exact hBare.1
      · exact hBare.2
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hK)
  have hc : 0 ≤ c := by
    dsimp only [c]
    exact div_nonneg (mul_nonneg (by positivity) (halfExponentialQuarticPoleWeight_nonneg hFar0.le)) hr.le
  obtain ⟨hI,hB⟩ := quadraticPhase_slice_integrable_integral_norm_le hκ hr hc e₀ F hJacMeas hDom
  rw [hScale] at hI hB
  refine ⟨hI,hB.trans_eq ?_⟩
  dsimp only [c]
  field_simp
  ring

end
end AggarwalHuang
