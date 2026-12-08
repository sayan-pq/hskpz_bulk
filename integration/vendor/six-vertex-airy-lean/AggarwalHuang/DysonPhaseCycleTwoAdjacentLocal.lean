import AggarwalHuang.MaskedQuadraticPhaseCycleTransfer
import AggarwalHuang.DysonMorseTwoAdjacentLocalIntegral
import AggarwalHuang.DysonSignedPhaseCycleCore
import AggarwalHuang.DysonPhaseCycleSeparatedCells

/-! # Two adjacent small global phase coordinates inherit the actual Gaussian bound -/
namespace AggarwalHuang
open Set Complex Filter MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 1200000 in
theorem norm_phase_cycle_two_adjacent_quadratic_pullback_eq
    {n : ℕ} (x : Fin n → ℝ) (t a b κ : ℝ) (hκ : 0 < κ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ) (p : FourPoleBoxPoint)
    (hW : positiveCurveExtension W₁ sₐ (dysonRadialPhaseParameter κ p.1.1)=dysonMorseRay G₁ d p.1.1)
    (hZ : positiveCurveExtension Z₁ sᵦ (dysonRadialPhaseParameter κ p.1.2)=dysonMorseRay G₂ (I*e) p.1.2)
    (hV : ‖deriv (dysonMorseRay G₁ d) p.1.1‖=κ * |p.1.1| *
      ‖(deriv (finiteDysonPhase t a x) (dysonMorseRay G₁ d p.1.1))⁻¹‖)
    (hU : ‖deriv (dysonMorseRay G₂ (I*e)) p.1.2‖=κ * |p.1.2| *
      ‖(deriv (finiteDysonPhase t b x) (dysonMorseRay G₂ (I*e) p.1.2))⁻¹‖)
    (hExp : Complex.exp
      (finiteDysonPhase t a x (positiveCurveExtension W₁ sₐ (dysonRadialPhaseParameter κ p.1.1))+
        finiteDysonPhase t b x (positiveCurveExtension W₂ sᵦ p.2.1)-
        finiteDysonPhase t b x (positiveCurveExtension Z₁ sᵦ (dysonRadialPhaseParameter κ p.1.2))-
        finiteDysonPhase t a x (positiveCurveExtension Z₂ sₐ p.2.2))=
      Complex.exp (((-κ*(p.1.1^2+p.1.2^2)/2-p.2.1-p.2.2:ℝ):ℂ))) :
    ‖|(κ*p.1.1)*(κ*p.1.2)| •
      dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ
        ((dysonRadialPhaseParameter κ p.1.1,dysonRadialPhaseParameter κ p.1.2),p.2)‖=
      ‖dysonMorseTwoAdjacentLocalGaussianCycle x t a b κ G₁ G₂ d e W₂ Z₂ sᵦ sₐ p‖ := by
  simp only [dysonSteepPhaseCycle,norm_smul,Real.norm_eq_abs,abs_abs,norm_div,norm_mul]
  rw [hExp]
  simp only [dysonSteepPhaseCycleGradientFactor,dysonMorseTwoAdjacentLocalGaussianCycle,
    dysonMorseTwoAdjacentLocalNumerator,dysonMorseTwoAdjacentLocalDenominator,
    norm_div,norm_mul,norm_neg,hW,hZ,hV,hU,abs_mul,abs_of_pos hκ]
  simp only [div_eq_mul_inv]
  ring

section Actual
variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 100000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hr : 0 < r) (hκ : 0 < κ)
    (hD₁ : dysonSaddleHessian x u₁ v₁*d^2=((-κ:ℝ):ℂ))
    (hD₂ : dysonSaddleHessian x u₂ v₂*e^2=((-κ:ℝ):ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ q,0 < (Z q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hWE : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))

include ht hv₁ hv₂ hMass₁ hMass₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
 hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hr hκ hD₁ hD₂ hScale hSmall₁ hSmall₂
 hWU hZU hWP hZP hWE hZE

set_option maxHeartbeats 1800000 in
theorem dyson_phase_cycle_two_adjacent_local_integrable_integral_le_log_eight
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 10*r)
    (W₁ Z₁ : C(Ioi (0:ℝ),ℂ)) (hW₁U : ∀ q,0 < (W₁ q).im) (hZ₁U : ∀ q,0 < (Z₁ q).im)
    (hW₁P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W₁ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZ₁P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ)) :
    let F := dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W Z₁ Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := dysonLocalPhaseMeasure P
    let ν := dysonFarPhaseMeasure P
    Integrable F ((μ.prod μ).prod (ν.prod ν)) ∧
      (∫ p,‖F p‖ ∂(μ.prod μ).prod (ν.prod ν)) ≤
        1000000000000000000000000000000000000*(Real.log P)^8 := by
  intro F μ ν
  let R := 10*r
  let Q := 100*(P^2)⁻¹
  let K := dysonMorseTwoAdjacentLocalGaussianCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
    κ G₁ G₂ d e W Z (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)
  have hR : 0 < R := by dsimp only [R];positivity
  have hP0 : 0 < P := by linarith only [hP]
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hRQ : κ*R^2/2=Q := by dsimp only [R,Q];nlinarith only [hScale]
  have hB₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := hBand₁.trans_lt (by norm_num)
  have hB₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2 := hBand₂.trans_lt (by norm_num)
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hDesc : dysonSaddleHessian x u₁ v₁*d^2=((-1*κ:ℝ):ℂ) := by simpa only [neg_one_mul] using hD₁
  have hAsc : dysonSaddleHessian x u₂ v₂*(I*e)^2=((1*κ:ℝ):ℂ) := by
    rw [mul_pow,I_sq]
    push_cast at hD₂ ⊢
    linear_combination -hD₂
  obtain ⟨ε₁,hε₁,hRay₁⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hB₁
    (Or.inr rfl) hG₁ hSrc₁ hTarget₁ hκ hDesc hdU hR.le hSmall₁ hQ hRQ.ge W₁ hW₁U
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₁P q)
  obtain ⟨ε₂,hε₂,hRay₂⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂ hB₂
    (Or.inl rfl) hG₂ hSrc₂ hTarget₂ hκ hAsc hIeU hR.le hSmall₂ hQ hRQ.ge Z₁ hZ₁U
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₁P q)
  obtain ⟨s₁,hBind₁⟩ := exists_signed_interval_quadratic_ray hκ hR W₁ (stieltjesSpectralPoint u₁ v₁) G₁ d hε₁
    (by intro p hp hSmall;exact hRay₁ p hp (hSmall.trans_eq hRQ))
  obtain ⟨s₂,hBind₂⟩ := exists_signed_interval_quadratic_ray hκ hR Z₁ (stieltjesSpectralPoint u₂ v₂) G₂ (I*e) hε₂
    (by intro p hp hSmall;exact hRay₂ p hp (hSmall.trans_eq hRQ))
  have hPhysical := dysonMorse_two_adjacent_local_cycle_integrable_integral_le_log_eight x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
    hd hNear he hr hκ hD₁ hD₂ hScale hSmall₁ hSmall₂ W Z hWU hZU hWP hZP hWE hZE hCenters
  have hKI : IntegrableOn K (maskedQuadraticPhysicalBoundCell R Q true true false false) fourPoleRealVolume := by
    change IntegrableOn K ((Icc (-R) R ×ˢ Icc (-R) R) ×ˢ (Ioi Q ×ˢ Ioi Q)) fourPoleRealVolume
    simpa only [IntegrableOn,fourPoleRealVolume,Measure.prod_restrict,R,Q] using hPhysical.1
  have hKB : (∫ p in maskedQuadraticPhysicalBoundCell R Q true true false false,‖K p‖ ∂fourPoleRealVolume) ≤
      1000000000000000000000000000000000000*(Real.log P)^8 := by
    change (∫ p in (Icc (-R) R ×ˢ Icc (-R) R) ×ˢ (Ioi Q ×ˢ Ioi Q),‖K p‖ ∂fourPoleRealVolume) ≤ _
    simpa only [fourPoleRealVolume,Measure.prod_restrict,R,Q] using hPhysical.2
  have hF : Measurable F := measurable_dysonSteepPhaseCycle x t _ _ W₁ W Z₁ Z _ _
  have hM : Measurable (fun p : FourPoleBoxPoint =>
      |maskedQuadraticPhaseDerivative κ true p.1.1*maskedQuadraticPhaseDerivative κ true p.1.2*
        maskedQuadraticPhaseDerivative κ false p.2.1*maskedQuadraticPhaseDerivative κ false p.2.2| •
      F (fourParameterMap (maskedQuadraticPhaseParameter κ true) (maskedQuadraticPhaseParameter κ true)
        (maskedQuadraticPhaseParameter κ false) (maskedQuadraticPhaseParameter κ false) p)) := by
    have hMap : Measurable (fourParameterMap (maskedQuadraticPhaseParameter κ true) (maskedQuadraticPhaseParameter κ true)
        (maskedQuadraticPhaseParameter κ false) (maskedQuadraticPhaseParameter κ false)) := by
      change Measurable (fun p : FourPoleBoxPoint => ((κ*p.1.1^2/2,κ*p.1.2^2/2),p.2))
      fun_prop
    exact (by
      change Measurable (fun p : FourPoleBoxPoint => |(κ*p.1.1)*(κ*p.1.2)*1*1|)
      simp only [mul_one]
      fun_prop : Measurable (fun p : FourPoleBoxPoint =>
      |maskedQuadraticPhaseDerivative κ true p.1.1*maskedQuadraticPhaseDerivative κ true p.1.2*
        maskedQuadraticPhaseDerivative κ false p.2.1*maskedQuadraticPhaseDerivative κ false p.2.2|)).smul (hF.comp hMap)
  have hCoord (s : Bool) {p : ℝ} (hp : p ∈ morseSignedOpenInterval R s) : |p| ≤ R ∧ p ≠ 0 := by
    refine ⟨abs_le.mpr (morseSignedOpenInterval_subset_Icc hR.le s hp),?_⟩
    cases s
    · exact ne_of_lt hp.2
    · exact ne_of_gt hp.1
  have hDom : ∀ p ∈ maskedQuadraticPhysicalCell R Q true true false false s₁ s₂ false false,
      ‖|maskedQuadraticPhaseDerivative κ true p.1.1*maskedQuadraticPhaseDerivative κ true p.1.2*
          maskedQuadraticPhaseDerivative κ false p.2.1*maskedQuadraticPhaseDerivative κ false p.2.2| •
        F (fourParameterMap (maskedQuadraticPhaseParameter κ true) (maskedQuadraticPhaseParameter κ true)
          (maskedQuadraticPhaseParameter κ false) (maskedQuadraticPhaseParameter κ false) p)‖ ≤ ‖K p‖ := by
    intro p hp
    change p ∈ (morseSignedOpenInterval R s₁ ×ˢ morseSignedOpenInterval R s₂) ×ˢ (Ioi Q ×ˢ Ioi Q) at hp
    have h₁ := hCoord s₁ hp.1.1
    have h₂ := hCoord s₂ hp.1.2
    have hV := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      hdU hSmall₁ h₁.1 hκ (Or.inr rfl) hDesc h₁.2
    have hU := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hIeU hSmall₂ h₂.1 hκ (Or.inl rfl) hAsc h₂.2
    have hPos : ((dysonRadialPhaseParameter κ p.1.1,dysonRadialPhaseParameter κ p.1.2),p.2) ∈
        (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0) := by
      exact ⟨⟨dysonRadialPhaseParameter_pos hκ h₁.2,dysonRadialPhaseParameter_pos hκ h₂.2⟩,
        ⟨hQ.trans hp.2.1,hQ.trans hp.2.2⟩⟩
    have hExp := dysonSteepPhaseCycle_exponential_eq x t _ _ W₁ W Z₁ Z
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) hW₁P hWP hZ₁P hZP hPos
    have hGaussian : (Real.exp (-dysonRadialPhaseParameter κ p.1.1-dysonRadialPhaseParameter κ p.1.2-p.2.1-p.2.2):ℂ)=
        Complex.exp (((-κ*(p.1.1^2+p.1.2^2)/2-p.2.1-p.2.2:ℝ):ℂ)) := by
      rw [Complex.ofReal_exp]
      congr 1
      unfold dysonRadialPhaseParameter
      push_cast
      ring
    have hEq := norm_phase_cycle_two_adjacent_quadratic_pullback_eq x t _ _ κ hκ W₁ W Z₁ Z
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) G₁ G₂ d e p
      (hBind₁ p.1.1 hp.1.1) (hBind₂ p.1.2 hp.1.2) hV hU (hExp.trans hGaussian)
    change ‖|(κ*p.1.1)*(κ*p.1.2)*1*1| •
      F ((dysonRadialPhaseParameter κ p.1.1,dysonRadialPhaseParameter κ p.1.2),p.2)‖ ≤ ‖K p‖
    simpa only [mul_one] using hEq.le
  have hResult := maskedQuadraticPhase_cycle_image_integrable_norm_le hκ hR hRQ
    true true false false s₁ s₂ false false F K hKI hKB hM.aestronglyMeasurable hDom
  change IntegrableOn F ((Ioo 0 Q ×ˢ Ioo 0 Q) ×ˢ (Ioi Q ×ˢ Ioi Q)) fourPoleRealVolume ∧
    (∫ p in (Ioo 0 Q ×ˢ Ioo 0 Q) ×ˢ (Ioi Q ×ˢ Ioi Q),‖F p‖ ∂fourPoleRealVolume) ≤ _ at hResult
  simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,fourPoleRealVolume,
    Measure.prod_restrict,Q] using hResult

end Actual

end
end AggarwalHuang
