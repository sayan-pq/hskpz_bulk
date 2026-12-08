import AggarwalHuang.DysonSignedPhaseCycleCore
import AggarwalHuang.DysonMorseUnsquaredPoleBoxIntegral
import AggarwalHuang.DysonSteepPhaseCycle

/-! # Actual unsquared pole integrals on two small steep-phase branches -/
namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

def dysonSteepPhaseUnsquaredPair {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖(deriv (finiteDysonPhase t a x) (positiveCurveExtension W sW p.1))⁻¹‖*
    ‖(deriv (finiteDysonPhase t b x) (positiveCurveExtension Z sZ p.2))⁻¹‖/
    ‖positiveCurveExtension W sW p.1-positiveCurveExtension Z sZ p.2‖

theorem dysonSteepPhaseUnsquaredPair_nonneg {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (p : ℝ × ℝ) :
    0 ≤ dysonSteepPhaseUnsquaredPair x t a b W Z sW sZ p := by unfold dysonSteepPhaseUnsquaredPair;positivity

theorem measurable_dysonSteepPhaseUnsquaredPair {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) :
    Measurable (dysonSteepPhaseUnsquaredPair x t a b W Z sW sZ) := by
  have hW := measurable_positiveComplexCurveExtension W sW
  have hZ := measurable_positiveComplexCurveExtension Z sZ
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  unfold dysonSteepPhaseUnsquaredPair
  fun_prop

theorem dyson_small_phase_unsquared_pair_integrable_integral_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ κ R : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2)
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
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ)) :
    let Q := κ*R^2/2
    let K := dysonSteepPhaseUnsquaredPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    IntegrableOn K (Ioo 0 Q ×ˢ Ioo 0 Q) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 Q ×ˢ Ioo 0 Q,K p ∂((volume : Measure ℝ).prod volume)) ≤ 6750*R := by
  intro Q K
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hAsc : dysonSaddleHessian x u₂ v₂*(I*e)^2=(κ:ℂ) := by
    calc
      _ = -(dysonSaddleHessian x u₂ v₂*e^2) := by rw [mul_pow,I_sq];ring
      _ = _ := by rw [hDir₂,neg_neg]
  obtain ⟨ε₁,hε₁,hRay₁⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hBand₁
    (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) hG₁ hSrc₁ hTarget₁ hκ
    (by simpa only [neg_one_mul,Complex.ofReal_neg] using hDir₁) hdU hR.le hR₁ hQ le_rfl W hWU
    (fun q => by simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hWP q)
  obtain ⟨ε₂,hε₂,hRay₂⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂ hBand₂
    (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hG₂ hSrc₂ hTarget₂ hκ
    (by simpa only [one_mul] using hAsc) hIe hR.le hR₂ hQ le_rfl Z hZU
    (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZP q)
  obtain ⟨s₁,hBind₁⟩ := exists_signed_interval_quadratic_ray hκ hR W (stieltjesSpectralPoint u₁ v₁) G₁ d hε₁ hRay₁
  obtain ⟨s₂,hBind₂⟩ := exists_signed_interval_quadratic_ray hκ hR Z (stieltjesSpectralPoint u₂ v₂) G₂ (I*e) hε₂ hRay₂
  let B := Icc (-R) R ×ˢ Icc (-R) R
  let J : ℝ × ℝ → ℝ := fun p => 9*curvedPoleBoxKernel (dysonMorseRay G₁ d) (dysonMorseRay G₂ (I*e)) p
  obtain ⟨hLL,hLLB⟩ := (dysonMorse_local_unsquared_poles_integrable_integral_le x ht hv₁ hv₂
    hMass₁ hMass₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hR hR₁ hR₂ hCenters).1
  have hLL' : IntegrableOn (curvedPoleBoxKernel (dysonMorseRay G₁ d) (dysonMorseRay G₂ (I*e))) B (volume.prod volume) := by
    simpa only [B,IntegrableOn,Measure.prod_restrict] using hLL
  have hLLB' : (∫ p in B,curvedPoleBoxKernel (dysonMorseRay G₁ d) (dysonMorseRay G₂ (I*e)) p ∂volume.prod volume) ≤ 750*R := by
    simpa only [B,Measure.prod_restrict] using hLLB
  have hJI : IntegrableOn J B (volume.prod volume) := hLL'.const_mul 9
  have hJN (p : ℝ × ℝ) : 0 ≤ J p := by dsimp only [J,curvedPoleBoxKernel];positivity
  have hJB : (∫ p in B,‖J p‖ ∂volume.prod volume) ≤ 6750*R := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hJN _)]
    rw [show J=(fun p => 9*curvedPoleBoxKernel (dysonMorseRay G₁ d) (dysonMorseRay G₂ (I*e)) p) from rfl,integral_const_mul]
    nlinarith only [hLLB']
  let S := morseSignedOpenInterval R s₁ ×ˢ morseSignedOpenInterval R s₂
  have hSub : S ⊆ B := Set.prod_mono (morseSignedOpenInterval_subset_Icc hR.le s₁) (morseSignedOpenInterval_subset_Icc hR.le s₂)
  have hJB' : (∫ p in S,‖J p‖ ∂volume.prod volume) ≤ 6750*R :=
    (setIntegral_mono_set hJI.norm (ae_of_all _ fun p => norm_nonneg (J p)) (ae_of_all _ fun _ hmem => hSub hmem)).trans hJB
  have hKMeas : Measurable K := measurable_dysonSteepPhaseUnsquaredPair x t _ _ W Z _ _
  have hJacMeas : Measurable (fun p : ℝ × ℝ => |(κ*p.1)*(κ*p.2)| • K
      (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)) := by
    have hMap : Measurable (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)) := by
      unfold twoParameterMap dysonRadialPhaseParameter;fun_prop
    exact (measurable_const.mul measurable_fst |>.mul (measurable_const.mul measurable_snd)).abs.smul (hKMeas.comp hMap)
  have hPoint (p : ℝ × ℝ) (hp : p ∈ S) :
      ‖|(κ*p.1)*(κ*p.2)| • K (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖ ≤ ‖J p‖ := by
    have hp₁ : |p.1| ≤ R := abs_le.mpr (hSub hp).1
    have hp₂ : |p.2| ≤ R := abs_le.mpr (hSub hp).2
    have hpNe₁ : p.1 ≠ 0 := by
      have hp1 := hp.1
      cases s₁
      · exact ne_of_lt (show p.1 < 0 from hp1.2)
      · exact ne_of_gt (show 0 < p.1 from hp1.1)
    have hpNe₂ : p.2 ≠ 0 := by
      have hp2 := hp.2
      cases s₂
      · exact ne_of_lt (show p.2 < 0 from hp2.2)
      · exact ne_of_gt (show 0 < p.2 from hp2.1)
    have hV₁ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hR₁ hp₁ hκ
      (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) (by simpa only [neg_one_mul,Complex.ofReal_neg] using hDir₁) hpNe₁
    have hV₂ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hR₂ hp₂ hκ
      (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) (by simpa only [one_mul] using hAsc) hpNe₂
    obtain ⟨v₁,hv₁',hv₁B⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hR₁ hp₁
    obtain ⟨v₂,hv₂',hv₂B⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hR₂ hp₂
    have hVel : ‖deriv (dysonMorseRay G₁ d) p.1‖*‖deriv (dysonMorseRay G₂ (I*e)) p.2‖ ≤ 9 := by
      rw [hv₁'.deriv,hv₂'.deriv]
      nlinarith only [hv₁B,hv₂B,norm_nonneg v₁,norm_nonneg v₂]
    have hEq : |(κ*p.1)*(κ*p.2)| *K (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)=
        ‖deriv (dysonMorseRay G₁ d) p.1‖*‖deriv (dysonMorseRay G₂ (I*e)) p.2‖*
          curvedPoleBoxKernel (dysonMorseRay G₁ d) (dysonMorseRay G₂ (I*e)) p := by
      dsimp only [K,dysonSteepPhaseUnsquaredPair,twoParameterMap,Prod.map]
      rw [hBind₁ p.1 hp.1,hBind₂ p.2 hp.2,hV₁,hV₂]
      simp only [curvedPoleBoxKernel,abs_mul,abs_of_pos hκ,div_eq_mul_inv]
      ring
    rw [norm_smul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs,
      abs_of_nonneg (dysonSteepPhaseUnsquaredPair_nonneg x t _ _ W Z _ _ _),hEq]
    rw [Real.norm_eq_abs,abs_of_nonneg (hJN p)]
    exact mul_le_mul_of_nonneg_right hVel (by unfold curvedPoleBoxKernel;positivity)
  obtain ⟨hI,hB⟩ := twoParameter_image_integrable_norm_le_of_dom
    (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) (fun p => κ*p) (fun p => κ*p)
    (measurableSet_morseSignedOpenInterval R s₁) (measurableSet_morseSignedOpenInterval R s₂)
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p)
    (injOn_dysonRadialPhaseParameter_signed hκ s₁) (injOn_dysonRadialPhaseParameter_signed hκ s₂)
    K J (hJI.mono_set hSub) hJB' hJacMeas.aestronglyMeasurable hPoint
  rw [image_dysonRadialPhaseParameter_signed hκ hR s₁,image_dysonRadialPhaseParameter_signed hκ hR s₂] at hI hB
  refine ⟨hI,?_⟩
  have hKN (p : ℝ × ℝ) : 0 ≤ K p := dysonSteepPhaseUnsquaredPair_nonneg x t _ _ W Z _ _ p
  simpa only [Q,Real.norm_eq_abs,abs_of_nonneg (hKN _)] using hB


theorem dyson_small_phase_unsquared_pair_dom_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ κ R : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2)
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
    {A : ℝ} (hA : 0 ≤ A) {F : ℝ × ℝ → ℂ}
    (hFM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict
      (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2))))
    (hDom : ∀ p ∈ Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2),‖F p‖ ≤ A*
      dysonSteepPhaseUnsquaredPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p) :
    IntegrableOn F (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2),‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 6750*A*R := by
  let T := Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)
  let K := dysonSteepPhaseUnsquaredPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
  obtain ⟨hK,hKB⟩ := dyson_small_phase_unsquared_pair_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hκ hDir₁ hDir₂
    hR hR₁ hR₂ hCenters W Z hWU hZU hWP hZP
  have hKI : IntegrableOn K T ((volume : Measure ℝ).prod volume) := hK
  have hMajor : IntegrableOn (fun p => A*K p) T ((volume : Measure ℝ).prod volume) := hKI.const_mul A
  have hDomAE : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,‖F p‖ ≤ A*K p :=
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono hDom
  have hFI : IntegrableOn F T ((volume : Measure ℝ).prod volume) := hMajor.mono' hFM hDomAE
  have hB := integral_mono_ae hFI.norm hMajor hDomAE
  rw [integral_const_mul] at hB
  have hScale := mul_le_mul_of_nonneg_left hKB hA
  exact ⟨hFI,hB.trans (hScale.trans_eq (by ring))⟩

end
end AggarwalHuang
