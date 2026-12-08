import AggarwalHuang.DysonBandPhaseBranchMorseCoordinate
import AggarwalHuang.DysonMorseRayPhaseJacobian
import AggarwalHuang.DysonSignedMorseCoreIntegral
import AggarwalHuang.QuadraticPhaseCycleTransfer

/-! # The actual small-phase four-cycle in physical Morse coordinates -/
namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section

/-- A constant sign of a quadratic ray selects one physical open interval. -/
theorem exists_signed_interval_quadratic_ray
    {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (W : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (G : OpenPartialHomeomorph ℂ ℂ) (d : ℂ)
    {ε : ℝ} (hε : ε=1 ∨ ε= -1)
    (hRay : ∀ p : ℝ,(hp : 0 < p) → κ*p^2/2 ≤ κ*R^2/2 →
      W ⟨κ*p^2/2,show 0 < κ*p^2/2 by positivity⟩=dysonMorseRay G d (ε*p)) :
    ∃ e : Bool,∀ p ∈ morseSignedOpenInterval R e,
      positiveCurveExtension W s (dysonRadialPhaseParameter κ p)=dysonMorseRay G d p := by
  rcases hε with rfl|rfl
  · refine ⟨true,?_⟩
    intro p hp
    change p ∈ Ioo 0 R at hp
    have hSmall : κ*p^2/2 ≤ κ*R^2/2 := by
      have hsq : p^2 ≤ R^2 := (sq_le_sq₀ hp.1.le hR.le).mpr hp.2.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hκ.le) (by norm_num)
    rw [dysonRadialPhaseParameter,positiveCurveExtension_of_pos W s (show 0 < κ*p^2/2 from div_pos (mul_pos hκ (pow_pos hp.1 2)) (by norm_num))]
    simpa only [one_mul] using hRay p hp.1 hSmall
  · refine ⟨false,?_⟩
    intro p hp
    change p ∈ Ioo (-R) 0 at hp
    have hPos : 0 < -p := neg_pos.mpr hp.2
    have hSmall : κ*(-p)^2/2 ≤ κ*R^2/2 := by
      have hsq : (-p)^2 ≤ R^2 := (sq_le_sq₀ (by positivity) hR.le).mpr (by linarith only [hp.1])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hκ.le) (by norm_num)
    have h := hRay (-p) hPos hSmall
    rw [dysonRadialPhaseParameter,positiveCurveExtension_of_pos W s
      (show 0 < κ*p^2/2 by have : p ≠ 0 := ne_of_lt hp.2; positivity)]
    simpa only [neg_sq,neg_one_mul,neg_neg] using h

set_option maxHeartbeats 1200000 in
/-- The physical ray velocities cancel the four absolute quadratic Jacobians. -/
theorem norm_signed_phase_cycle_quadratic_pullback_eq
    {n : ℕ} (x : Fin n → ℝ) (t a b κ : ℝ) (hκ : 0 < κ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (e₁ e₂ f₁ f₂ : Bool) (p : FourPoleBoxPoint)
    (hW₁ : positiveCurveExtension W₁ sₐ (dysonRadialPhaseParameter κ p.1.1)=dysonMorseRay G₁ d p.1.1)
    (hW₂ : positiveCurveExtension W₂ sᵦ (dysonRadialPhaseParameter κ p.2.1)=dysonMorseRay G₂ e p.2.1)
    (hZ₁ : positiveCurveExtension Z₁ sᵦ (dysonRadialPhaseParameter κ p.1.2)=dysonMorseRay G₂ (I*e) p.1.2)
    (hZ₂ : positiveCurveExtension Z₂ sₐ (dysonRadialPhaseParameter κ p.2.2)=dysonMorseRay G₁ (I*d) p.2.2)
    (hV₁ : ‖deriv (dysonMorseRay G₁ d) p.1.1‖=κ * |p.1.1| *
      ‖(deriv (finiteDysonPhase t a x) (dysonMorseRay G₁ d p.1.1))⁻¹‖)
    (hV₂ : ‖deriv (dysonMorseRay G₂ e) p.2.1‖=κ * |p.2.1| *
      ‖(deriv (finiteDysonPhase t b x) (dysonMorseRay G₂ e p.2.1))⁻¹‖)
    (hU₁ : ‖deriv (dysonMorseRay G₂ (I*e)) p.1.2‖=κ * |p.1.2| *
      ‖(deriv (finiteDysonPhase t b x) (dysonMorseRay G₂ (I*e) p.1.2))⁻¹‖)
    (hU₂ : ‖deriv (dysonMorseRay G₁ (I*d)) p.2.2‖=κ * |p.2.2| *
      ‖(deriv (finiteDysonPhase t a x) (dysonMorseRay G₁ (I*d) p.2.2))⁻¹‖)
    (hExp : ‖Complex.exp
      (finiteDysonPhase t a x (dysonConjugateIf e₁ (positiveCurveExtension W₁ sₐ (dysonRadialPhaseParameter κ p.1.1)))-
       finiteDysonPhase t b x (dysonConjugateIf f₁ (positiveCurveExtension Z₁ sᵦ (dysonRadialPhaseParameter κ p.1.2)))+
       finiteDysonPhase t b x (dysonConjugateIf e₂ (positiveCurveExtension W₂ sᵦ (dysonRadialPhaseParameter κ p.2.1)))-
       finiteDysonPhase t a x (dysonConjugateIf f₂ (positiveCurveExtension Z₂ sₐ (dysonRadialPhaseParameter κ p.2.2))))‖=
       ‖dysonMorseFourGaussianWeight κ p‖) :
    ‖|(κ*p.1.1)*(κ*p.1.2)*(κ*p.2.1)*(κ*p.2.2)| •
      dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂
        (fourParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
          (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖=
      ‖dysonMorseFourSignedWeightedKernel κ G₁ G₂ d e e₁ e₂ f₁ f₂ p‖ := by
  simp only [fourParameterMap,dysonSignedSteepPhaseCycle,
    norm_smul,Real.norm_eq_abs,abs_abs,norm_div,norm_mul]
  dsimp only [Prod.map]
  rw [hExp]
  simp only [dysonSignedSteepPhaseCycleGradientFactor,dysonMorseFourSignedWeightedKernel,
    conjugatedFourPoleCycle,norm_mul,norm_div,norm_dysonConjugateIf,norm_neg,
    hW₁,hW₂,hZ₁,hZ₂,hV₁,hV₂,hU₁,hU₂,abs_mul,abs_of_pos hκ]
  simp only [div_eq_mul_inv]
  ring

end
end AggarwalHuang

namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section

/-- The positive four-dimensional phase box uses the interleaved cycle coordinates. -/
def dysonPhaseCoreBox (Q : ℝ) : Set FourPoleBoxPoint :=
  (Ioo 0 Q ×ˢ Ioo 0 Q) ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)

set_option maxHeartbeats 1600000 in
/-- The actual upper branches inherit the signed physical Morse-core bound. -/
theorem dyson_signed_phase_cycle_core_integrable_integral_le_log
    {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ κ P a b Q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hκ : 0 < κ) (hD₁ : dysonSaddleHessian x u₁ v₁*d^2=((-κ:ℝ):ℂ))
    (hD₂ : dysonSaddleHessian x u₂ v₂*e^2=((-κ:ℝ):ℂ))
    (hP : 2 ≤ P) (hGraph₁ : dysonGraphEdge t x u₁ v₁=a)
    (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hSep : (10000*P^10)⁻¹ ≤ |a-b|) (hOuter : 6*ρ ≤ 4*P)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2)
    (hQ : 0 < Q) (hQMax : Q ≤ κ*ρ^2/2)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (hW₁ : ∀ q,finiteDysonPhase t a x (W₁ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hW₂ : ∀ q,finiteDysonPhase t b x (W₂ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZ₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (e₁ e₂ f₁ f₂ : Bool) :
    IntegrableOn (dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e₁ e₂ f₁ f₂)
      (dysonPhaseCoreBox Q) fourPoleRealVolume ∧
    (∫ p in dysonPhaseCoreBox Q,‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e₁ e₂ f₁ f₂ p‖
      ∂fourPoleRealVolume) ≤ 288684000000*Real.log P := by
  subst a
  subst b
  let R := Real.sqrt (2*Q/κ)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRSq : R^2=2*Q/κ := Real.sq_sqrt (by positivity)
  have hRQ : κ*R^2/2=Q := by rw [hRSq];field_simp [hκ.ne']
  have hRρ : R ≤ ρ := by
    apply (sq_le_sq₀ hR.le hρ.le).mp
    rw [hRSq]
    apply (div_le_iff₀ hκ).mpr
    nlinarith only [hQMax]
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hDesc₁ : dysonSaddleHessian x u₁ v₁*d^2=((-1*κ:ℝ):ℂ) := by simpa only [neg_one_mul] using hD₁
  have hDesc₂ : dysonSaddleHessian x u₂ v₂*e^2=((-1*κ:ℝ):ℂ) := by simpa only [neg_one_mul] using hD₂
  have hAsc₁ : dysonSaddleHessian x u₁ v₁*(I*d)^2=((1*κ:ℝ):ℂ) := by
    rw [mul_pow,I_sq]
    push_cast at hD₁ ⊢
    linear_combination -hD₁
  have hAsc₂ : dysonSaddleHessian x u₂ v₂*(I*e)^2=((1*κ:ℝ):ℂ) := by
    rw [mul_pow,I_sq]
    push_cast at hD₂ ⊢
    linear_combination -hD₂
  obtain ⟨ε₁,hε₁,hRay₁⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hBand₁
    (Or.inr rfl) hG₁ hSrc₁ hTarget₁ hκ hDesc₁ hdU hρ.le hρ₁ hQ hQMax W₁ hWU₁
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₁ q)
  obtain ⟨ε₂,hε₂,hRay₂⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂ hBand₂
    (Or.inr rfl) hG₂ hSrc₂ hTarget₂ hκ hDesc₂ he hρ.le hρ₂ hQ hQMax W₂ hWU₂
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₂ q)
  obtain ⟨ε₃,hε₃,hRay₃⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂ hBand₂
    (Or.inl rfl) hG₂ hSrc₂ hTarget₂ hκ hAsc₂ hIe hρ.le hρ₂ hQ hQMax Z₁ hZU₁
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₁ q)
  obtain ⟨ε₄,hε₄,hRay₄⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hBand₁
    (Or.inl rfl) hG₁ hSrc₁ hTarget₁ hκ hAsc₁ hId hρ.le hρ₁ hQ hQMax Z₂ hZU₂
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₂ q)
  obtain ⟨s₁,hBind₁⟩ := exists_signed_interval_quadratic_ray hκ hR W₁ (stieltjesSpectralPoint u₁ v₁) G₁ d hε₁
    (by intro p hp hSmall; exact hRay₁ p hp (hSmall.trans_eq hRQ))
  obtain ⟨s₂,hBind₂⟩ := exists_signed_interval_quadratic_ray hκ hR W₂ (stieltjesSpectralPoint u₂ v₂) G₂ e hε₂
    (by intro p hp hSmall; exact hRay₂ p hp (hSmall.trans_eq hRQ))
  obtain ⟨s₃,hBind₃⟩ := exists_signed_interval_quadratic_ray hκ hR Z₁ (stieltjesSpectralPoint u₂ v₂) G₂ (I*e) hε₃
    (by intro p hp hSmall; exact hRay₃ p hp (hSmall.trans_eq hRQ))
  obtain ⟨s₄,hBind₄⟩ := exists_signed_interval_quadratic_ray hκ hR Z₂ (stieltjesSpectralPoint u₁ v₁) G₁ (I*d) hε₄
    (by intro p hp hSmall; exact hRay₄ p hp (hSmall.trans_eq hRQ))
  let F := dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
    W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e₁ e₂ f₁ f₂
  let K := dysonMorseFourSignedWeightedKernel κ G₁ G₂ d e e₁ e₂ f₁ f₂
  obtain ⟨hKI,hKB⟩ := dysonMorse_signed_fourPole_core_integrable_integral_le_log x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
    hκ.le hP rfl rfl hSep hOuter e₁ e₂ f₁ f₂
  have hF : Measurable F := measurable_dysonSignedSteepPhaseCycle x t _ _ W₁ W₂ Z₁ Z₂ _ _ e₁ e₂ f₁ f₂
  have hM : Measurable (fun p : FourPoleBoxPoint =>
      |(κ*p.1.1)*(κ*p.1.2)*(κ*p.2.1)*(κ*p.2.2)| •
      F (fourParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
        (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)) := by
    have hQMap : Measurable (fourParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
        (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)) := by
      unfold fourParameterMap dysonRadialPhaseParameter
      fun_prop
    exact (by fun_prop : Measurable (fun p : FourPoleBoxPoint =>
      |(κ*p.1.1)*(κ*p.1.2)*(κ*p.2.1)*(κ*p.2.2)|)).smul (hF.comp hQMap)
  have hCoord (s : Bool) {p : ℝ} (hp : p ∈ morseSignedOpenInterval R s) : |p| ≤ ρ ∧ p ≠ 0 := by
    have hBox := morseSignedOpenInterval_subset_Icc hR.le s hp
    refine ⟨(abs_le.mpr hBox).trans hRρ,?_⟩
    cases s
    · exact ne_of_lt hp.2
    · exact ne_of_gt hp.1
  have hDom : ∀ p ∈ (morseSignedOpenInterval R s₁ ×ˢ morseSignedOpenInterval R s₃) ×ˢ
      (morseSignedOpenInterval R s₂ ×ˢ morseSignedOpenInterval R s₄),
      ‖|(κ*p.1.1)*(κ*p.1.2)*(κ*p.2.1)*(κ*p.2.2)| •
        F (fourParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
          (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖ ≤ ‖K p‖ := by
    intro p hp
    have h₁ := hCoord s₁ hp.1.1
    have h₂ := hCoord s₂ hp.2.1
    have h₃ := hCoord s₃ hp.1.2
    have h₄ := hCoord s₄ hp.2.2
    have hV₁ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      hdU hρ₁ h₁.1 hκ (Or.inr rfl) hDesc₁ h₁.2
    have hV₂ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      he hρ₂ h₂.1 hκ (Or.inr rfl) hDesc₂ h₂.2
    have hU₁ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hIe hρ₂ h₃.1 hκ (Or.inl rfl) hAsc₂ h₃.2
    have hU₂ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      hId hρ₁ h₄.1 hκ (Or.inl rfl) hAsc₁ h₄.2
    have hPos : fourParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
        (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p ∈
        (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0) := by
      change (0 < κ*p.1.1^2/2 ∧ 0 < κ*p.1.2^2/2) ∧ (0 < κ*p.2.1^2/2 ∧ 0 < κ*p.2.2^2/2)
      have h₁N := h₁.2;have h₂N := h₂.2;have h₃N := h₃.2;have h₄N := h₄.2
      exact ⟨⟨by positivity,by positivity⟩,⟨by positivity,by positivity⟩⟩
    have hExp := norm_dysonSignedSteepPhaseCycle_exponential_eq x t _ _ W₁ W₂ Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e₁ e₂ f₁ f₂
      hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂ hPos
    have hGaussian : Real.exp
        (-(dysonRadialPhaseParameter κ p.1.1)-dysonRadialPhaseParameter κ p.1.2-
          dysonRadialPhaseParameter κ p.2.1-dysonRadialPhaseParameter κ p.2.2)=
        ‖dysonMorseFourGaussianWeight κ p‖ := by
      rw [dysonMorseFourGaussianWeight,Complex.norm_exp,Complex.ofReal_re]
      congr 1
      unfold dysonRadialPhaseParameter
      ring
    have hEq := norm_signed_phase_cycle_quadratic_pullback_eq x t _ _ κ hκ W₁ W₂ Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) G₁ G₂ d e e₁ e₂ f₁ f₂ p
      (hBind₁ p.1.1 hp.1.1) (hBind₂ p.2.1 hp.2.1) (hBind₃ p.1.2 hp.1.2) (hBind₄ p.2.2 hp.2.2)
      hV₁ hV₂ hU₁ hU₂ (hExp.trans hGaussian)
    exact hEq.le
  have hResult := quadraticPhase_cycle_image_integrable_norm_le hκ hR hRρ s₁ s₃ s₂ s₄ F K
    hKI hKB hM.aestronglyMeasurable hDom
  simpa only [hRQ,dysonPhaseCoreBox] using hResult

end
end AggarwalHuang
