import AggarwalHuang.DysonPhaseCycleThreeLocal
import AggarwalHuang.DysonMorseThreeLocalDirectionIntegral

/-! # The opposite three-local phase cell with the original observation phases -/
namespace AggarwalHuang
open Set Complex Metric Filter MeasureTheory
open scoped Topology
noncomputable section

def oppositeThreeLocalPhysicalOrderEquiv : FourPoleBoxPoint ≃ᵐ ((ℝ×(ℝ×ℝ))×ℝ) where
  toFun p := ((p.2.1,(p.2.2,p.1.2)),p.1.1)
  invFun p := ((p.2,p.1.2.2),(p.1.1,p.1.2.1))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := by
    change Measurable (fun p : FourPoleBoxPoint => ((p.2.1,(p.2.2,p.1.2)),p.1.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ((ℝ×(ℝ×ℝ))×ℝ) => ((p.2,p.1.2.2),(p.1.1,p.1.2.1)))
    fun_prop

theorem measurePreserving_oppositeThreeLocalPhysicalOrderEquiv
    (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂] :
    MeasurePreserving oppositeThreeLocalPhysicalOrderEquiv ((μ₁.prod ν₁).prod (μ₂.prod ν₂))
      ((μ₂.prod (ν₂.prod ν₁)).prod μ₁) := by
  have h₁ := Measure.measurePreserving_swap (μ := μ₁.prod ν₁) (ν := μ₂.prod ν₂)
  have h₂ := (Measure.measurePreserving_swap (μ := μ₂) (ν := ν₂)).prod
    (Measure.measurePreserving_swap (μ := μ₁) (ν := ν₁))
  have h₃ := measurePreserving_threeLocalPhysicalOrderEquiv ν₂ μ₂ ν₁ μ₁
  exact h₃.comp (h₂.comp h₁)

set_option maxHeartbeats 1200000 in
theorem norm_phase_cycle_opposite_three_local_quadratic_pullback_eq
    {n : ℕ} (x : Fin n → ℝ) (t a b κ : ℝ) (hκ : 0 < κ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (D E : ℂ) (p : FourPoleBoxPoint)
    (hW₂ : positiveCurveExtension W₂ sᵦ (dysonRadialPhaseParameter κ p.2.1)=dysonMorseRay G₂ (I*E) p.2.1)
    (hZ₁ : positiveCurveExtension Z₁ sᵦ (dysonRadialPhaseParameter κ p.1.2)=dysonMorseRay G₂ E p.1.2)
    (hZ₂ : positiveCurveExtension Z₂ sₐ (dysonRadialPhaseParameter κ p.2.2)=dysonMorseRay G₁ D p.2.2)
    (hV₂ : ‖deriv (dysonMorseRay G₂ (I*E)) p.2.1‖=κ * |p.2.1| *
      ‖(deriv (finiteDysonPhase t b x) (dysonMorseRay G₂ (I*E) p.2.1))⁻¹‖)
    (hU₁ : ‖deriv (dysonMorseRay G₂ E) p.1.2‖=κ * |p.1.2| *
      ‖(deriv (finiteDysonPhase t b x) (dysonMorseRay G₂ E p.1.2))⁻¹‖)
    (hU₂ : ‖deriv (dysonMorseRay G₁ D) p.2.2‖=κ * |p.2.2| *
      ‖(deriv (finiteDysonPhase t a x) (dysonMorseRay G₁ D p.2.2))⁻¹‖)
    (hExp : Complex.exp
      (finiteDysonPhase t a x (positiveCurveExtension W₁ sₐ p.1.1)+
        finiteDysonPhase t b x (positiveCurveExtension W₂ sᵦ (dysonRadialPhaseParameter κ p.2.1))-
        finiteDysonPhase t b x (positiveCurveExtension Z₁ sᵦ (dysonRadialPhaseParameter κ p.1.2))-
        finiteDysonPhase t a x (positiveCurveExtension Z₂ sₐ (dysonRadialPhaseParameter κ p.2.2)))=
      Complex.exp (((-κ*(p.2.2^2+p.1.2^2+p.2.1^2)/2-p.1.1:ℝ):ℂ))) :
    ‖|(κ*p.1.2)*(κ*p.2.1)*(κ*p.2.2)| •
      dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ
        ((p.1.1,dysonRadialPhaseParameter κ p.1.2),
          (dysonRadialPhaseParameter κ p.2.1,dysonRadialPhaseParameter κ p.2.2))‖=
      ‖dysonMorseThreeLocalGaussianCycle x t a κ G₁ G₂ D E W₁ sₐ (oppositeThreeLocalPhysicalOrderEquiv p)‖ := by
  simp only [dysonSteepPhaseCycle,norm_smul,Real.norm_eq_abs,abs_abs,norm_div,norm_mul]
  rw [hExp]
  simp only [dysonSteepPhaseCycleGradientFactor,dysonMorseThreeLocalGaussianCycle,
    dysonMorseThreeLocalNumerator,dysonMorseThreeLocalDenominator,oppositeThreeLocalPhysicalOrderEquiv,
    MeasurableEquiv.coe_mk,Equiv.coe_fn_mk,norm_div,norm_mul,norm_neg,
    hW₂,hZ₁,hZ₂,hV₂,hU₁,hU₂,abs_mul,abs_of_pos hκ]
  rw [norm_sub_rev (dysonMorseRay G₁ D p.2.2) (dysonMorseRay G₂ (I*E) p.2.1),
    norm_sub_rev (dysonMorseRay G₁ D p.2.2) (positiveCurveExtension W₁ sₐ p.1.1),
    norm_sub_rev (dysonMorseRay G₂ E p.1.2) (dysonMorseRay G₂ (I*E) p.2.1),
    norm_sub_rev (dysonMorseRay G₂ E p.1.2) (positiveCurveExtension W₁ sₐ p.1.1)]
  simp only [div_eq_mul_inv]
  ring

section Actual
variable {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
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
    (hSrc₁ : G₁.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : closedBall 0 (v₂/1600) ⊆ G₂.target)
    (d e : ℂ) (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hr : 0 < r) (hκ : 0 < κ)
    (hD : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hE : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹)
    (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 10*r)
    (W : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₁ v₁)))
include ht hv₁ hv₂ hMass₁ hMass₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
 hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hr hκ hD hE hScale hSmall₁ hSmall₂ hCenters
 hWUpper hWPhase hWEndpoint

set_option maxHeartbeats 1800000 in
theorem dyson_phase_cycle_opposite_three_local_integrable_integral_le_log_eight
    (W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hW₂U : ∀ q,0 < (W₂ q).im) (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hW₂P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W₂ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZ₁P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₂ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)) :
    let F := dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := dysonLocalPhaseMeasure P
    let ν := dysonFarPhaseMeasure P
    Integrable F ((ν.prod μ).prod (μ.prod μ)) ∧
      (∫ p,‖F p‖ ∂(ν.prod μ).prod (μ.prod μ)) ≤
        1000000000000000000000000000000000000*(Real.log P)^8 := by
  intro F μ ν
  let R := 10*r
  let Q := 100*(P^2)⁻¹
  let α := (volume : Measure ℝ).restrict (Icc (-R) R)
  let β := (volume : Measure ℝ).restrict (Ioi Q)
  let D := I*d
  let E := I*e
  let K₀ := dysonMorseThreeLocalGaussianCycle x t (dysonGraphEdge t x u₁ v₁) κ G₁ G₂ D E W (stieltjesSpectralPoint u₁ v₁)
  let K := fun p : FourPoleBoxPoint => K₀ (oppositeThreeLocalPhysicalOrderEquiv p)
  have hR : 0 < R := by dsimp only [R];positivity
  have hP0 : 0 < P := by linarith only [hP]
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hRQ : κ*R^2/2=Q := by dsimp only [R,Q];nlinarith only [hScale]
  have hB₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := hBand₁.trans_lt (by norm_num)
  have hB₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2 := hBand₂.trans_lt (by norm_num)
  have hDNorm : ‖D‖=1 := by dsimp only [D];simpa only [norm_mul,norm_I,one_mul] using hd
  have hDU : ‖D‖ ≤ (8/7:ℝ) := by rw [hDNorm];norm_num
  have hEU : ‖E‖ ≤ (8/7:ℝ) := by dsimp only [E];simpa only [norm_mul,norm_I,one_mul] using he
  have hIEU : ‖I*E‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hEU
  have hNearPlus : ‖E-D‖ ≤ (1/7:ℝ) := by
    simpa only [D,E,←mul_sub,norm_mul,norm_I,one_mul] using hNear
  have hDPlus : dysonSaddleHessian x u₁ v₁*D^2=((1*κ:ℝ):ℂ) := by
    dsimp only [D]
    rw [mul_pow,I_sq]
    push_cast at hD ⊢
    linear_combination -hD
  have hEPlus : dysonSaddleHessian x u₂ v₂*E^2=((1*κ:ℝ):ℂ) := by
    dsimp only [E]
    rw [mul_pow,I_sq]
    push_cast at hE ⊢
    linear_combination -hE
  have hIEDesc : dysonSaddleHessian x u₂ v₂*(I*E)^2=((-1*κ:ℝ):ℂ) := by
    rw [mul_pow,I_sq]
    push_cast at hEPlus ⊢
    linear_combination -hEPlus
  obtain ⟨ε₁,hε₁,hRay₁⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂ hB₂
    (Or.inr rfl) hG₂ hSrc₂ hTarget₂ hκ hIEDesc hIEU hR.le hSmall₂ hQ hRQ.ge W₂ hW₂U
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₂P q)
  obtain ⟨ε₂,hε₂,hRay₂⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂ hB₂
    (Or.inl rfl) hG₂ hSrc₂ hTarget₂ hκ hEPlus hEU hR.le hSmall₂ hQ hRQ.ge Z₁ hZ₁U
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₁P q)
  obtain ⟨ε₃,hε₃,hRay₃⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hB₁
    (Or.inl rfl) hG₁ hSrc₁ hTarget₁ hκ hDPlus hDU hR.le hSmall₁ hQ hRQ.ge Z₂ hZ₂U
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₂P q)
  obtain ⟨s₁,hBind₁⟩ := exists_signed_interval_quadratic_ray hκ hR W₂ (stieltjesSpectralPoint u₂ v₂) G₂ (I*E) hε₁
    (by intro p hp hSmall;exact hRay₁ p hp (hSmall.trans_eq hRQ))
  obtain ⟨s₂,hBind₂⟩ := exists_signed_interval_quadratic_ray hκ hR Z₁ (stieltjesSpectralPoint u₂ v₂) G₂ E hε₂
    (by intro p hp hSmall;exact hRay₂ p hp (hSmall.trans_eq hRQ))
  obtain ⟨s₃,hBind₃⟩ := exists_signed_interval_quadratic_ray hκ hR Z₂ (stieltjesSpectralPoint u₁ v₁) G₁ D hε₃
    (by intro p hp hSmall;exact hRay₃ p hp (hSmall.trans_eq hRQ))
  have hPhysical := dysonMorse_three_local_gaussian_integrable_integral_le_log_eight_of_direction x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
    D E hDNorm hNearPlus hEU hr hκ (Or.inl rfl) hDPlus hEPlus hScale hSmall₁ hSmall₂ hCenters W hWUpper
    (by intro q;simpa only [one_mul] using hWPhase q) hWEndpoint
  have hMP := measurePreserving_oppositeThreeLocalPhysicalOrderEquiv β α α α
  have hKInt : Integrable K ((β.prod α).prod (α.prod α)) := hMP.integrable_comp_of_integrable hPhysical.1
  have hKBound : (∫ p,‖K p‖ ∂(β.prod α).prod (α.prod α)) ≤
      1000000000000000000000000000000000000*(Real.log P)^8 :=
    (hMP.integral_comp' (fun p => ‖K₀ p‖)).le.trans hPhysical.2
  have hKI : IntegrableOn K (maskedQuadraticPhysicalBoundCell R Q false true true true) fourPoleRealVolume := by
    change IntegrableOn K ((Ioi Q ×ˢ Icc (-R) R) ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) fourPoleRealVolume
    simpa only [IntegrableOn,fourPoleRealVolume,Measure.prod_restrict,α,β] using hKInt
  have hKB : (∫ p in maskedQuadraticPhysicalBoundCell R Q false true true true,‖K p‖ ∂fourPoleRealVolume) ≤
      1000000000000000000000000000000000000*(Real.log P)^8 := by
    change (∫ p in (Ioi Q ×ˢ Icc (-R) R) ×ˢ (Icc (-R) R ×ˢ Icc (-R) R),‖K p‖ ∂fourPoleRealVolume) ≤ _
    simpa only [fourPoleRealVolume,Measure.prod_restrict,α,β] using hKBound
  have hF : Measurable F := measurable_dysonSteepPhaseCycle x t _ _ W W₂ Z₁ Z₂ _ _
  have hM : Measurable (fun p : FourPoleBoxPoint =>
      |maskedQuadraticPhaseDerivative κ false p.1.1*maskedQuadraticPhaseDerivative κ true p.1.2*
        maskedQuadraticPhaseDerivative κ true p.2.1*maskedQuadraticPhaseDerivative κ true p.2.2| •
      F (fourParameterMap (maskedQuadraticPhaseParameter κ false) (maskedQuadraticPhaseParameter κ true)
        (maskedQuadraticPhaseParameter κ true) (maskedQuadraticPhaseParameter κ true) p)) := by
    have hMap : Measurable (fourParameterMap (maskedQuadraticPhaseParameter κ false) (maskedQuadraticPhaseParameter κ true)
        (maskedQuadraticPhaseParameter κ true) (maskedQuadraticPhaseParameter κ true)) := by
      change Measurable (fun p : FourPoleBoxPoint => ((p.1.1,κ*p.1.2^2/2),(κ*p.2.1^2/2,κ*p.2.2^2/2)))
      fun_prop
    exact (by
      change Measurable (fun p : FourPoleBoxPoint => |1*(κ*p.1.2)*(κ*p.2.1)*(κ*p.2.2)|)
      simp only [one_mul]
      fun_prop : Measurable (fun p : FourPoleBoxPoint =>
        |maskedQuadraticPhaseDerivative κ false p.1.1*maskedQuadraticPhaseDerivative κ true p.1.2*
          maskedQuadraticPhaseDerivative κ true p.2.1*maskedQuadraticPhaseDerivative κ true p.2.2|)).smul (hF.comp hMap)
  have hCoord (s : Bool) {p : ℝ} (hp : p ∈ morseSignedOpenInterval R s) : |p| ≤ R ∧ p ≠ 0 := by
    refine ⟨abs_le.mpr (morseSignedOpenInterval_subset_Icc hR.le s hp),?_⟩
    cases s
    · exact ne_of_lt hp.2
    · exact ne_of_gt hp.1
  have hDom : ∀ p ∈ maskedQuadraticPhysicalCell R Q false true true true false s₂ s₁ s₃,
      ‖|maskedQuadraticPhaseDerivative κ false p.1.1*maskedQuadraticPhaseDerivative κ true p.1.2*
          maskedQuadraticPhaseDerivative κ true p.2.1*maskedQuadraticPhaseDerivative κ true p.2.2| •
        F (fourParameterMap (maskedQuadraticPhaseParameter κ false) (maskedQuadraticPhaseParameter κ true)
          (maskedQuadraticPhaseParameter κ true) (maskedQuadraticPhaseParameter κ true) p)‖ ≤ ‖K p‖ := by
    intro p hp
    change p ∈ (Ioi Q ×ˢ morseSignedOpenInterval R s₂) ×ˢ (morseSignedOpenInterval R s₁ ×ˢ morseSignedOpenInterval R s₃) at hp
    have h₁ := hCoord s₁ hp.2.1
    have h₂ := hCoord s₂ hp.1.2
    have h₃ := hCoord s₃ hp.2.2
    have hV₂ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hIEU hSmall₂ h₁.1 hκ (Or.inr rfl) hIEDesc h₁.2
    have hU₁ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hEU hSmall₂ h₂.1 hκ (Or.inl rfl) hEPlus h₂.2
    have hU₂ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      hDU hSmall₁ h₃.1 hκ (Or.inl rfl) hDPlus h₃.2
    have hPos : ((p.1.1,dysonRadialPhaseParameter κ p.1.2),
        (dysonRadialPhaseParameter κ p.2.1,dysonRadialPhaseParameter κ p.2.2)) ∈
        (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0) := by
      exact ⟨⟨hQ.trans hp.1.1,dysonRadialPhaseParameter_pos hκ h₂.2⟩,
        ⟨dysonRadialPhaseParameter_pos hκ h₁.2,dysonRadialPhaseParameter_pos hκ h₃.2⟩⟩
    have hExp := dysonSteepPhaseCycle_exponential_eq x t _ _ W W₂ Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) hWPhase hW₂P hZ₁P hZ₂P hPos
    have hGaussian : (Real.exp (-p.1.1-dysonRadialPhaseParameter κ p.1.2-
        dysonRadialPhaseParameter κ p.2.1-dysonRadialPhaseParameter κ p.2.2):ℂ)=
        Complex.exp (((-κ*(p.2.2^2+p.1.2^2+p.2.1^2)/2-p.1.1:ℝ):ℂ)) := by
      rw [Complex.ofReal_exp]
      congr 1
      unfold dysonRadialPhaseParameter
      push_cast
      ring
    have hEq := norm_phase_cycle_opposite_three_local_quadratic_pullback_eq x t _ _ κ hκ W W₂ Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) G₁ G₂ D E p
      (hBind₁ p.2.1 hp.2.1) (hBind₂ p.1.2 hp.1.2) (hBind₃ p.2.2 hp.2.2) hV₂ hU₁ hU₂ (hExp.trans hGaussian)
    change ‖|1*(κ*p.1.2)*(κ*p.2.1)*(κ*p.2.2)| • F
      ((p.1.1,dysonRadialPhaseParameter κ p.1.2),
        (dysonRadialPhaseParameter κ p.2.1,dysonRadialPhaseParameter κ p.2.2))‖ ≤ ‖K p‖
    simpa only [one_mul] using hEq.le
  have hResult := maskedQuadraticPhase_cycle_image_integrable_norm_le hκ hR hRQ
    false true true true false s₂ s₁ s₃ F K hKI hKB hM.aestronglyMeasurable hDom
  change IntegrableOn F ((Ioi Q ×ˢ Ioo 0 Q) ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) fourPoleRealVolume ∧
    (∫ p in (Ioi Q ×ˢ Ioo 0 Q) ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖F p‖ ∂fourPoleRealVolume) ≤ _ at hResult
  simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,fourPoleRealVolume,
    Measure.prod_restrict,Q] using hResult

end Actual

end
end AggarwalHuang
