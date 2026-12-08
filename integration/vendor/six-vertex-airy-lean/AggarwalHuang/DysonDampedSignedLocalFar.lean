import AggarwalHuang.DysonPhaseLocalFarPairIntegral
import AggarwalHuang.DysonMorseActualLocalFarPoint
import AggarwalHuang.DysonDampedGraphResiduePositiveFarPointwise
import AggarwalHuang.DysonDampedSignedMorseDomination
import AggarwalHuang.HalfQuarticMorseStripIntegral

/-! # Actual local-descent/far-ascent damped graph--residue integration -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_damped_signed_graph_residue_local_far_integrable_log_four {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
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
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| = (10000*P^10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hdLower : (6/7:ℝ) ≤ ‖d‖) (hdUpper : ‖d‖ ≤ 8/7)
    (hr : 0 < r) (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u₁ v₁*d^2=((-κ:ℝ):ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall : 10*r ≤ v₁/6400)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ)) (eW eZ : Bool) :
    let F := dysonDampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) z₀ eW eZ
    let Q := 100*(P^2)⁻¹
    IntegrableOn F (Ioo 0 Q ×ˢ Ioi Q) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 Q ×ˢ Ioi Q,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        27924480000000000000000*Real.exp 2*(Real.log P)^4 := by
  intro F Q
  let R := 10*r
  let T := Ioi Q
  let C := dysonNearFarLogConstant P
  let A₀ := 232704*Real.exp 2*C^3/r
  let K := fun p : ℝ×ℝ => A₀*halfExponentialQuarticPoleWeight p.2
  have hR : 0 < R := by dsimp only [R];positivity
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hP,sq_nonneg (P-1)])
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hQEq : κ*R^2/2=Q := by dsimp only [R,Q];nlinarith only [hScale]
  have hBand₁Strict : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := hBand₁.trans_lt (by norm_num)
  have hBand₂Strict : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2 := hBand₂.trans_lt (by norm_num)
  have hWPhase' (q : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    rw [hWPhase];push_cast;ring
  have hZEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₂ hMass₂ k₂ hBand₂Strict 1 Z hZUpper
    (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZPhase q)
  have hDirection' : dysonSaddleHessian x u₁ v₁*d^2=(((-1)*κ:ℝ):ℂ) := by simpa only [neg_one_mul] using hDirection
  obtain ⟨ε,hεSign,hRay⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hBand₁Strict
    (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) hG hSrc hTarget hκ hDirection' hdUpper hR.le hSmall hQ hQEq.ge W hWUpper hWPhase'
  have hPhaseBound (p : ℝ) (hp : p ∈ Icc (-R) R) : κ*p^2/2 ≤ Q := by
    have hκHalf : 0 ≤ κ/2 := by positivity
    have hS : (κ/2)*r^2=(P^2)⁻¹ := by nlinarith only [hScale]
    have h := local_quadratic_phase_mem_Icc hκHalf hr.le hS (abs_le.mpr hp)
    have hUpper : (κ/2)*p^2 ≤ Q := h.2
    nlinarith only [hUpper]
  have hNonzero (e : Bool) (p : ℝ) (hp : p ∈ morseSignedOpenInterval R e) : p ≠ 0 := by
    cases e
    · change p ∈ Ioo (-R) 0 at hp
      exact hp.2.ne
    · change p ∈ Ioo 0 R at hp
      exact hp.1.ne'
  have hChoice : ∃ e : Bool,∀ (p : ℝ) (hp : p ∈ morseSignedOpenInterval R e),
      W ⟨κ*p^2/2,by have hpNe := hNonzero e p hp;change 0 < κ*p^2/2;positivity⟩=dysonMorseRay G d p := by
    rcases hεSign with rfl|rfl
    · refine ⟨true,?_⟩
      intro p hp
      change p ∈ Ioo 0 R at hp
      have hBox : p ∈ Icc (-R) R := ⟨by linarith only [hp.1,hR],hp.2.le⟩
      simpa only [one_mul] using hRay p hp.1 (hPhaseBound p hBox)
    · refine ⟨false,?_⟩
      intro p hp
      change p ∈ Ioo (-R) 0 at hp
      have hBox : -p ∈ Icc (-R) R := ⟨by linarith only [hp.2,hR],by linarith only [hp.1]⟩
      simpa only [neg_sq,neg_one_mul,neg_neg] using hRay (-p) (neg_pos.mpr hp.2) (hPhaseBound (-p) hBox)
  obtain ⟨e,hAgree⟩ := hChoice
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀];positivity
  obtain ⟨hKI,hKB⟩ := halfQuartic_morse_strip_integrable_integral_norm_le hP2 hr hA₀
  have hKInt : IntegrableOn K (Icc (-R) R ×ˢ T) ((volume : Measure ℝ).prod volume) := hKI
  have hKBound : (∫ p in Icc (-R) R ×ˢ T,‖K p‖ ∂((volume : Measure ℝ).prod volume)) ≤
      27924480000000000000000*Real.exp 2*(Real.log P)^4 := by
    have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
    have hCup : C ≤ 10000*Real.log P := (dysonNearFarLogConstant_bounds hP2).2
    have hCube := pow_le_pow_left₀ hC0 hCup 3
    have hScale := mul_le_mul_of_nonneg_left hCube
      (by positivity : 0 ≤ 120000*232704*Real.exp 2*Real.log P)
    have hCancel : 120000*A₀*r*Real.log P=120000*232704*Real.exp 2*C^3*Real.log P := by
      dsimp only [A₀];field_simp [hr.ne']
    have h := hKB.trans_eq hCancel
    dsimp only [K,R,T,Q] at h ⊢
    nlinarith only [h,hScale]
  have hFMeas : Measurable F := measurable_dysonDampedSignedGraphResiduePhaseKernel x t _ _ W Z _ _ z₀ eW eZ
  have hJacMeas : AEStronglyMeasurable (fun p : ℝ×ℝ => |κ*p.1| •
      F (dysonRadialPhaseParameter κ p.1,p.2))
      ((((volume : Measure ℝ).prod volume).restrict (morseSignedOpenInterval R e ×ˢ T))) := by
    apply Measurable.aestronglyMeasurable
    have hMap : Measurable (fun p : ℝ×ℝ => (dysonRadialPhaseParameter κ p.1,p.2)) := by
      unfold dysonRadialPhaseParameter;fun_prop
    exact (by fun_prop : Measurable (fun p : ℝ×ℝ => |κ*p.1|)).smul (hFMeas.comp hMap)
  have hDom (p : ℝ×ℝ) (hp : p ∈ morseSignedOpenInterval R e ×ˢ T) :
      ‖|κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2)‖ ≤ ‖K p‖ := by
    have hpBox := morseSignedOpenInterval_subset_Icc hR.le e hp.1
    have hpNe := hNonzero e p.1 hp.1
    have hqLocal : 0 < κ*p.1^2/2 := by positivity
    have hrFar : 0 < p.2 := hQ.trans hp.2
    have hWPoint : positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) (κ*p.1^2/2)=
        dysonMorseRay G d p.1 := by
      rw [positiveCurveExtension_of_pos W _ hqLocal]
      exact hAgree p.1 hp.1
    let w := dysonMorseRay G d p.1
    let z := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) p.2
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let δ := (a-b)/t
    let C₀ := (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re-
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re-δ*(a+b)/2
    have hWActual : finiteDysonPhase t a x w=
        finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-((κ*p.1^2/2:ℝ):ℂ) := by
      have h := hWPhase ⟨κ*p.1^2/2,hqLocal⟩
      rw [hAgree p.1 hp.1] at h
      exact h
    have hZActual : finiteDysonPhase t b x z=
        finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(p.2:ℂ) := by
      dsimp only [z]
      rw [positiveCurveExtension_of_pos Z _ hrFar]
      exact hZPhase ⟨p.2,hrFar⟩
    have hHeightW := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁
      hBand₁Strict (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) W hWUpper hWPhase' ⟨κ*p.1^2/2,hqLocal⟩
    rw [hAgree p.1 hp.1] at hHeightW
    have hHeightZ := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₂ hMass₂ k₂
      hBand₂Strict (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) Z hZUpper
      (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZPhase q) ⟨p.2,hrFar⟩
    have hHalfW : Real.sqrt t/8*Real.exp (-4*(κ*p.1^2/2)) ≤ w.im := by
      have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*(κ*p.1^2/2)))
      nlinarith only [hHeightW,h]
    have hHalfZ : Real.sqrt t/8*Real.exp (-4*p.2) ≤ z.im := by
      dsimp only [z]
      rw [positiveCurveExtension_of_pos Z _ hrFar]
      have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*p.2))
      nlinarith only [hHeightZ,h]
    have hZUpper' : 0 < z.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*p.2)).trans_le hHalfZ
    have hGeometry := dyson_damped_cut_positive_far_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ hBand₁
      hP hN hT hInv hA hAP hX ha hb hShift hOrder hqLocal hp.2.le hZUpper' hz₀ hWActual hZActual hEndpoint hHalfW hHalfZ
    have hPair := dysonMorse_near_far_scaled_real_pair_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      (by linarith only [hP] : 100000 ≤ P) hN hT hInv hA hAP hX ha hb hShift.le G hG hSrc hTarget d hdLower hdUpper
      hr hκ (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) hDirection' hScale hSmall Z hZUpper
      (fun q => by rw [hZPhase];push_cast;ring) hZEndpoint (abs_le.mpr hpBox) hp.2.le
    let U := finiteDysonPhase t a x w-((δ*(a+b)/2:ℝ):ℂ)
    let V := finiteDysonPhase t b x z
    have hPhase : (U-V).re=C₀-κ*p.1^2/2-p.2 := by
      dsimp only [U,V,C₀]
      rw [hWActual,hZActual]
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
      ring
    have hLocalUpper : κ*p.1^2/2 ≤ 100 := by
      have h := hPhaseBound p.1 hpBox
      dsimp only [Q] at h
      nlinarith only [h,hε1]
    have hwUpper : 0 < w.im := by
      change 0 < (dysonMorseRay G d p.1).im
      rw [←hAgree p.1 hp.1]
      exact hWUpper ⟨κ*p.1^2/2,hqLocal⟩
    have hWc : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(((-1)*(κ*p.1^2/2):ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hWActual
    have hZc : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-(((-1)*p.2:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZActual
    have hDistances := dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
      (by linarith only [hP] : 1 ≤ P) hN hT hInv hA hAP hX ha hb hShift.le hqLocal.le hrFar.le
      (by have hqp : 100*(P^2)⁻¹ < p.2 := hp.2;linarith only [hqp,hqLocal,hε])
      (by norm_num : |(-1:ℝ)|=1) hWc hZc hHalfW hHalfZ
    have hPhaseRaw : (finiteDysonPhase t a x w-finiteDysonPhase t b x z-((δ*(a+b)/2:ℝ):ℂ)).re=C₀-κ*p.1^2/2-p.2 := by
      convert hPhase using 1
      dsimp only [U,V]
      congr 1
      ring
    have hBound := norm_damped_signed_morse_kernel_le_half_quartic x hC hqLocal.le hLocalUpper hrFar hr
      (g₁:=deriv (dysonMorseRay G d) p.1) (g₂:=(deriv (finiteDysonPhase t b x) z)⁻¹)
      hwUpper hZUpper' hDistances.1 hGeometry hPhaseRaw hPair eW eZ
    have hVelocity := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget
      hdUpper hSmall (abs_le.mpr hpBox) hκ (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) hDirection' hpNe
    have hNorm : ‖|κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2)‖=
        ‖dysonConjugateIf eW (deriv (dysonMorseRay G d) p.1)*dysonConjugateIf eZ ((deriv (finiteDysonPhase t b x) z)⁻¹)*
          Complex.exp (finiteDysonPhase t a x (dysonConjugateIf eW w)-finiteDysonPhase t b x (dysonConjugateIf eZ z)-((δ*(a+b)/2:ℝ):ℂ))*
          exponentialArmLogCut δ (dysonConjugateIf eW w) (dysonConjugateIf eZ z) z₀/
          (dysonConjugateIf eW w-dysonConjugateIf eZ z)^2‖ := by
      dsimp only [F,dysonDampedSignedGraphResiduePhaseKernel,dysonDampedSignedGraphResiduePointKernel,dysonRadialPhaseParameter]
      rw [hWPoint]
      simp only [norm_smul,Real.norm_eq_abs,abs_abs,norm_div,norm_pow,norm_mul,norm_dysonConjugateIf,norm_neg,hVelocity]
      rw [abs_mul,abs_of_pos hκ]
      ring
    rw [hNorm]
    exact hBound.trans_eq (by dsimp only [K,A₀];rw [Real.norm_of_nonneg (mul_nonneg hA₀ (halfExponentialQuarticPoleWeight_nonneg hrFar.le))])
  have hJacNormMeas : AEStronglyMeasurable (fun p : ℝ×ℝ => |κ*p.1| •
      ‖F (dysonRadialPhaseParameter κ p.1,p.2)‖)
      ((((volume : Measure ℝ).prod volume).restrict (morseSignedOpenInterval R e ×ˢ T))) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hJacMeas.norm
  obtain ⟨hI,hB⟩ := quadraticPhase_pair_image_integrable_norm_le hκ hR e measurableSet_Ioi (fun p => ‖F p‖) K
    hKInt hKBound hJacNormMeas (fun p hp => by
      simpa only [norm_smul,Real.norm_eq_abs,abs_abs,norm_norm,abs_of_nonneg (norm_nonneg _)] using hDom p hp)
  rw [hQEq] at hI hB
  exact ⟨hI.mono' hFMeas.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl),by simpa only [norm_norm] using hB⟩

end
end AggarwalHuang
