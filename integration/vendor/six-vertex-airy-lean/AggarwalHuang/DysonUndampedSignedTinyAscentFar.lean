import AggarwalHuang.DysonPhaseLocalFarPairIntegral
import AggarwalHuang.DysonMorseActualLocalFarPoint
import AggarwalHuang.DysonUndampedEndpointGeometry
import AggarwalHuang.UndampedEndpointLogCutoff
import AggarwalHuang.UndampedPhaseDomination

import AggarwalHuang.HalfQuarticMorseStripIntegral

/-! # Principal endpoint integration with a tiny ascent and a far descent -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_undamped_signed_graph_residue_tiny_ascent_far_integrable_log_eight {m : ℕ}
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
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hdLower : (6/7:ℝ) ≤ ‖d‖) (hdUpper : ‖d‖ ≤ 8/7)
    (hr : 0 < r) (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u₁ v₁*d^2=(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall : 10*r ≤ v₁/6400)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) (eW eZ : Bool) :
    let F := fun p : ℝ×ℝ => dysonUndampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      Z W (stieltjesSpectralPoint u₁ v₁) z₀ eW eZ (p.2,p.1)
    let Q := (P^2)⁻¹/10000
    IntegrableOn F (Ioo 0 Q ×ˢ Ioi (100*(P^2)⁻¹)) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 Q ×ˢ Ioi (100*(P^2)⁻¹),‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        1000000000000000000000000000000*(Real.log P)^8 := by
  intro F Q
  let R := r/100
  let T := Ioi (100*(P^2)⁻¹)
  let C := dysonNearFarLogConstant P
  let A₀ := 19200*C^3/r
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
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)*((1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_one,mul_one] using hWPhase q
  have hZEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₁ hMass₁ k₁ hBand₁Strict (-1) Z hZUpper
    (fun q => by rw [hZPhase];push_cast;ring)
  have hDirection' : dysonSaddleHessian x u₁ v₁*d^2=(((1)*κ:ℝ):ℂ) := by simpa only [one_mul] using hDirection
  have hRSmall : R ≤ v₁/6400 := (by dsimp only [R];linarith only [hr] : R ≤ 10*r).trans hSmall
  obtain ⟨ε,hεSign,hRay⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hBand₁Strict
    (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hG hSrc hTarget hκ hDirection' hdUpper hR.le hRSmall hQ hQEq.ge W hWUpper hWPhase'
  have hPhaseBound (p : ℝ) (hp : p ∈ Icc (-R) R) : κ*p^2/2 ≤ Q := by
    have hSq := (sq_le_sq₀ (by positivity : 0 ≤ |p|) hR.le).mpr (abs_le.mpr hp)
    rw [sq_abs] at hSq
    nlinarith only [hSq,hQEq,hκ]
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
  have hSub : Icc (-R) R ×ˢ T ⊆ Icc (-(10*r)) (10*r) ×ˢ T := by
    intro p hp
    exact ⟨⟨by dsimp only [R] at hp ⊢;linarith only [hp.1.1,hr],by dsimp only [R] at hp ⊢;linarith only [hp.1.2,hr]⟩,hp.2⟩
  have hKInt : IntegrableOn K (Icc (-R) R ×ˢ T) ((volume : Measure ℝ).prod volume) := hKI.mono_set hSub
  have hKMon : (∫ p in Icc (-R) R ×ˢ T,‖K p‖ ∂((volume : Measure ℝ).prod volume)) ≤
      ∫ p in Icc (-(10*r)) (10*r) ×ˢ T,‖K p‖ ∂((volume : Measure ℝ).prod volume) :=
    setIntegral_mono_set hKI.norm (ae_of_all _ fun _ => norm_nonneg _) hSub.eventuallyLE
  have hKBound : (∫ p in Icc (-R) R ×ˢ T,‖K p‖ ∂((volume : Measure ℝ).prod volume)) ≤
      1000000000000000000000000000000*(Real.log P)^8 := by
    have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
    have hCup : C ≤ 10000*Real.log P := (dysonNearFarLogConstant_bounds hP2).2
    have hCube := pow_le_pow_left₀ hC0 hCup 3
    have hScale := mul_le_mul_of_nonneg_left hCube
      (by positivity : 0 ≤ 120000*19200*Real.log P)
    have hCancel : 120000*A₀*r*Real.log P=120000*19200*C^3*Real.log P := by
      dsimp only [A₀];field_simp [hr.ne']
    have h := hKMon.trans (hKB.trans_eq hCancel)
    have hL : (1/2:ℝ) ≤ Real.log P := dyson_log_two_le_log_count hP2
    have hPow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hL 4
    have hPow' := mul_le_mul_of_nonneg_right hPow (pow_nonneg hLogP0 4)
    have hL8 : 0 ≤ (Real.log P)^8 := pow_nonneg hLogP0 8
    dsimp only [K,R,T,Q] at h ⊢
    nlinarith only [h,hScale,hPow',hL8]
  have hWEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₁ hMass₁ k₁ hBand₁Strict 1 W hWUpper hWPhase'
  obtain ⟨hc,hCut⟩ := dyson_undamped_endpoint_log_geometry x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift Z W hZUpper hWUpper hZPhase hWPhase hZEndpoint hWEndpoint hz₀ hEndpoint
  let c := (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀-dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)).re
  have hFMeas : Measurable F := (measurable_dysonUndampedSignedGraphResiduePhaseKernel x t _ Z W _ z₀ eW eZ).comp measurable_swap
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
    have hrFar : 0 < p.2 := (by positivity : 0 < 100*(P^2)⁻¹).trans hp.2
    have hWPoint : positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) (κ*p.1^2/2)=
        dysonMorseRay G d p.1 := by
      rw [positiveCurveExtension_of_pos W _ hqLocal]
      exact hAgree p.1 hp.1
    let w := dysonMorseRay G d p.1
    let z := positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) p.2
    let a := dysonGraphEdge t x u₁ v₁
    have hWActual : finiteDysonPhase t a x w=
        finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+((κ*p.1^2/2:ℝ):ℂ) := by
      have h := hWPhase ⟨κ*p.1^2/2,hqLocal⟩
      rw [hAgree p.1 hp.1] at h
      exact h
    have hZActual : finiteDysonPhase t a x z=
        finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(p.2:ℂ) := by
      dsimp only [z]
      rw [positiveCurveExtension_of_pos Z _ hrFar]
      exact hZPhase ⟨p.2,hrFar⟩
    have hWUpper' : 0 < w.im := by dsimp only [w];rw [←hAgree p.1 hp.1];exact hWUpper _
    have hZUpper' : 0 < z.im := by dsimp only [z];rw [positiveCurveExtension_of_pos Z _ hrFar];exact hZUpper _
    have hD : 0 < ‖w-z‖ := by
      apply norm_pos_iff.mpr
      apply sub_ne_zero.mpr
      intro he
      have h := congrArg (finiteDysonPhase t a x) he
      rw [hWActual,hZActual] at h
      have hR := congrArg Complex.re h
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hR
      linarith only [hR,hqLocal,hrFar]
    have hLocalUpper : κ*p.1^2/2 ≤ (P^2)⁻¹/10000 := hPhaseBound p.1 hpBox
    have hLog := abs_log_sub_tiny_phase_le hε hc.1 hc.2.2.2 hqLocal.le hLocalUpper
    have hCutPoint := hCut ⟨p.2,hrFar⟩ ⟨κ*p.1^2/2,hqLocal⟩ hLog.1 eW eZ
    rw [hAgree p.1 hp.1,←positiveCurveExtension_of_pos Z (stieltjesSpectralPoint u₁ v₁) hrFar] at hCutPoint
    change ‖rationalArmLogCut (dysonConjugateIf eW z) (dysonConjugateIf eZ w) z₀‖ ≤
      5*C+22*(p.2+κ*p.1^2/2)+|Real.log (|κ*p.1^2/2-c|)| at hCutPoint
    have hLogConst := dyson_phase_cutoff_log_constants hP2
    have hLogB : |Real.log (|κ*p.1^2/2-c|)| ≤ C := hLog.2.trans hLogConst
    have hLocalOne : κ*p.1^2/2 ≤ 1 := by nlinarith only [hLocalUpper,hε1,hε]
    have hCut300 : ‖rationalArmLogCut (dysonConjugateIf eW z) (dysonConjugateIf eZ w) z₀‖ ≤ 300*C*(1+p.2) := by
      have hCq := mul_nonneg (sub_nonneg.mpr hC) hrFar.le
      nlinarith only [hCutPoint,hLogB,hLocalOne,hC,hCq,hrFar]
    have hPair := dysonMorse_near_far_scaled_real_pair_le x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁ hBand₁ hBand₁
      (by linarith only [hP] : 100000 ≤ P) hN hT hInv hA hAP hX ha ha (by simp;positivity) G hG hSrc hTarget d hdLower hdUpper
      hr hκ (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hDirection' hScale hSmall Z hZUpper
      (fun q => by rw [hZPhase];push_cast;ring) hZEndpoint ((abs_le.mpr hpBox).trans (by dsimp only [R];linarith only [hr])) hp.2.le
    have hVelocity := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget
      hdUpper hSmall ((abs_le.mpr hpBox).trans (by dsimp only [R];linarith only [hr])) hκ (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hDirection' hpNe
    have hPhase : (finiteDysonPhase t a x z-finiteDysonPhase t a x w).re= -(κ*p.1^2/2)-p.2 := by
      rw [hZActual,hWActual]
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
      ring
    have hBase := norm_dysonUndampedSignedGraphResiduePointKernel_le (t:=t) (a:=a) (q:=κ*p.1^2/2) (r:=p.2) x hZUpper' hWUpper' (by simpa only [norm_sub_rev] using hD) hPhase
      (le_rfl : ‖rationalArmLogCut (dysonConjugateIf eW z) (dysonConjugateIf eZ w) z₀‖ ≤ _)
    have hDomScalar := undamped_morse_far_half_quartic_domination hC0 hqLocal.le hrFar hr
      (by positivity : 0 ≤ ‖deriv (dysonMorseRay G d) p.1‖*‖(deriv (finiteDysonPhase t a x) z)⁻¹‖/‖w-z‖^2)
      (norm_nonneg (rationalArmLogCut (dysonConjugateIf eW z) (dysonConjugateIf eZ w) z₀))
      (by convert hPair using 1; dsimp only [w,z,a,C]; ring) hCut300
    have hFPoint : F (dysonRadialPhaseParameter κ p.1,p.2)=dysonUndampedSignedGraphResiduePointKernel x t a eW eZ z₀ z w := by
      dsimp only [F,dysonUndampedSignedGraphResiduePhaseKernel,dysonRadialPhaseParameter]
      rw [hWPoint]
    have hBase' : ‖dysonUndampedSignedGraphResiduePointKernel x t a eW eZ z₀ z w‖ ≤
        Real.exp (-(κ*p.1^2/2)-p.2)*(‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*
          ‖(deriv (finiteDysonPhase t a x) z)⁻¹‖/‖w-z‖^2)*
          ‖rationalArmLogCut (dysonConjugateIf eW z) (dysonConjugateIf eZ w) z₀‖ := by
      convert hBase using 1
      rw [norm_sub_rev z w]
      ring
    calc
      ‖|κ*p.1| • F (dysonRadialPhaseParameter κ p.1,p.2)‖=
          |κ*p.1| *‖dysonUndampedSignedGraphResiduePointKernel x t a eW eZ z₀ z w‖ := by
        rw [hFPoint,norm_smul,Real.norm_eq_abs,abs_abs]
      _ ≤ |κ*p.1| *(Real.exp (-(κ*p.1^2/2)-p.2)*
          (‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*‖(deriv (finiteDysonPhase t a x) z)⁻¹‖/‖w-z‖^2)*
          ‖rationalArmLogCut (dysonConjugateIf eW z) (dysonConjugateIf eZ w) z₀‖) :=
        mul_le_mul_of_nonneg_left hBase' (abs_nonneg _)
      _ = Real.exp (-(κ*p.1^2/2)-p.2)*
          (‖deriv (dysonMorseRay G d) p.1‖*‖(deriv (finiteDysonPhase t a x) z)⁻¹‖/‖w-z‖^2)*
          ‖rationalArmLogCut (dysonConjugateIf eW z) (dysonConjugateIf eZ w) z₀‖ := by
        rw [hVelocity,abs_mul,abs_of_pos hκ]
        dsimp only [a,w]
        ring
      _ ≤ _ := hDomScalar.trans_eq (by dsimp only [K,A₀];rw [Real.norm_of_nonneg (mul_nonneg hA₀ (halfExponentialQuarticPoleWeight_nonneg hrFar.le))])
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
