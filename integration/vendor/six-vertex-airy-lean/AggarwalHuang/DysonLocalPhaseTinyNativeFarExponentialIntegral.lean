import AggarwalHuang.DysonLocalTinyFarExponentialIntegral
import AggarwalHuang.QuadraticLinearPhaseTripleTransfer
import AggarwalHuang.DysonRadialMorseArmTransfer
import AggarwalHuang.DysonMorseRayPhaseJacobian
import AggarwalHuang.RadialFarCountTransfer
import AggarwalHuang.FiniteRadialQuadrantAssembly
import AggarwalHuang.DysonSignedPhaseCycleCore

/-! # Actual local descent phase, tiny native core, and far ascent coordinates -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6500000

def dysonLocalPhaseTinyNativeFarQEMeasure (κ r P : ℝ) : Measure ThreeParameterPoint :=
  ((volume : Measure ℝ).restrict (Ioo 0 (100*(P^2)⁻¹))).prod
    ((volume.restrict (Icc (-(r/30)) (r/30) ∩ {s : ℝ | κ*s^2/2 ≤ (P^2)⁻¹/1000})).prod
      (volume.restrict (Ioi (100*(P^2)⁻¹))))

def dysonLocalPhaseTinyNativeFarExponentialKernel {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u₁ v₁ u₂ v₂ : ℝ) (W : C(Ioi (0:ℝ),ℂ)) (S : ℝ → ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (τ : ThreeParameterPoint → ℂ) (e f g : Bool) (p : ThreeParameterPoint) : ℂ :=
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁)
  let Z₀ := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
  let w := dysonConjugateIf e (W₀ p.1)
  let c := dysonConjugateIf f (S p.2.1)
  let z := dysonConjugateIf g (Z₀ p.2.2)
  let VW := -(deriv (finiteDysonPhase t a x) (W₀ p.1))⁻¹
  let VZ := (deriv (finiteDysonPhase t b x) (Z₀ p.2.2))⁻¹
  let weight := Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z
  τ p*(dysonConjugateIf e VW*dysonConjugateIf f (deriv S p.2.1)*dysonConjugateIf g VZ*weight/
    ((w-c)*(w-z)*(c-z)))

theorem measurable_dysonLocalPhaseTinyNativeFarExponentialKernel {m : ℕ}
    (x : Fin (m+1) → ℝ) (t u₁ v₁ u₂ v₂ : ℝ) (W : C(Ioi (0:ℝ),ℂ))
    (S : ℝ → ℂ) (hS : Continuous S) (Z : C(Ioi (0:ℝ),ℂ))
    (τ : ThreeParameterPoint → ℂ) (hτ : Measurable τ) (e f g : Bool) :
    Measurable (dysonLocalPhaseTinyNativeFarExponentialKernel x t u₁ v₁ u₂ v₂ W S Z τ e f g) := by
  have hW := measurable_positiveComplexCurveExtension W (stieltjesSpectralPoint u₁ v₁)
  have hZ := measurable_positiveComplexCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
  have hV := measurable_deriv S
  have hDa := measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x)
  have hDb := measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f).measurable
  have hg := (continuous_dysonConjugateIf g).measurable
  have hFa : Measurable (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₁ v₁)) := by
    exact (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
  have hFb : Measurable (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂)) := by
    exact (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
  have hp₁ : Measurable (fun p : ThreeParameterPoint => p.1) := measurable_fst
  have hp₂ : Measurable (fun p : ThreeParameterPoint => p.2.1) := measurable_fst.comp measurable_snd
  have hp₃ : Measurable (fun p : ThreeParameterPoint => p.2.2) := measurable_snd.comp measurable_snd
  have hw := he.comp (hW.comp hp₁)
  have hc := hf.comp (hS.measurable.comp hp₂)
  have hz := hg.comp (hZ.comp hp₃)
  have hVW := he.comp ((hDa.comp (hW.comp hp₁)).inv.neg)
  have hVC := hf.comp (hV.comp hp₂)
  have hVZ := hg.comp ((hDb.comp (hZ.comp hp₃)).inv)
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  have hExp := Complex.continuous_exp.measurable.comp
    ((measurable_const (a := ((((a-b)/t:ℝ):ℂ)))).mul hc)
  have hWeight := (((measurable_const (a := Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ)))).mul
    hExp).mul (hFa.comp hw)).div (hFb.comp hz)
  have hDenom := ((hw.sub hc).mul (hw.sub hz)).mul (hc.sub hz)
  exact hτ.mul ((((hVW.mul hVC).mul hVZ).mul hWeight).div hDenom)

theorem norm_local_phase_tiny_native_far_quadratic_linear_pullback_eq {m : ℕ}
    (x : Fin (m+1) → ℝ) (t u₁ v₁ u₂ v₂ κ c : ℝ) (hκ : 0 < κ)
    (G : OpenPartialHomeomorph ℂ ℂ) (d : ℂ) (W : C(Ioi (0:ℝ),ℂ)) (S : ℝ → ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (τ : ThreeParameterPoint → ℂ) (e f g : Bool) (p : ThreeParameterPoint)
    (hW : positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) (dysonRadialPhaseParameter κ p.1)=
      dysonMorseRay G d p.1)
    (hC : S (c*p.2.1)=dysonMorseRay G (I*d) p.2.1)
    (hVW : ‖deriv (dysonMorseRay G d) p.1‖=κ*|p.1| *
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) (dysonMorseRay G d p.1))⁻¹‖)
    (hVC : ‖deriv S (c*p.2.1)‖=‖deriv (dysonMorseRay G (I*d)) p.2.1‖) :
    ‖|κ*p.1| • dysonLocalPhaseTinyNativeFarExponentialKernel x t u₁ v₁ u₂ v₂ W S Z τ e f g
      (threeParameterMap (dysonRadialPhaseParameter κ) (fun s => c*s) id p)‖=
      ‖dysonLocalTinyFarExponentialKernel x t u₁ v₁ u₂ v₂ G d Z
        (fun q => τ (dysonRadialPhaseParameter κ q.1.1,(c*q.1.2,q.2))) e f g ((p.1,p.2.1),p.2.2)‖ := by
  rcases p with ⟨p,s,q⟩
  simp only [dysonLocalPhaseTinyNativeFarExponentialKernel,dysonLocalTinyFarExponentialKernel,
    threeParameterMap,Prod.map_fst,Prod.map_snd,id_eq,hW,hC,norm_smul,Real.norm_eq_abs,abs_abs,
    norm_mul,norm_div,norm_dysonConjugateIf,norm_neg,hVW,hVC,abs_mul,abs_of_pos hκ]
  dsimp only [Prod.map,id]
  ring

theorem dyson_local_phase_tiny_native_far_exponential_arm_integrable_integral_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ α : ℝ}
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
    (d : ℂ) (hd : ‖d‖=1) (hr : 0 < r) (hκ : 0 < κ)
    (hDirection : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall : 10*r ≤ v₁/6400)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hSU : ∀ s,0 < (S s).im)
    (hSP : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((κ*s^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ q,0 < (Z q).im)
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (τ : ThreeParameterPoint → ℂ) (hτ : Measurable τ) (hτB : ∀ p,‖τ p‖ ≤ 1)
    (hα : α=1 ∨ α= -1) (e f g : Bool) :
    let Q := 100*(P^2)⁻¹
    let J := Ioo 0 Q ×ˢ (signedClippedOpenInterval κ (r/30) ((P^2)⁻¹/1000) α ×ˢ Ioi Q)
    let F := dysonLocalPhaseTinyNativeFarExponentialKernel x t u₁ v₁ u₂ v₂ W S Z τ e f g
    IntegrableOn F J threeParameterVolume ∧ (∫ p in J,‖F p‖ ∂threeParameterVolume) ≤
      100000000000000000000000*(Real.log P)^3 := by
  intro Q J F
  let R := 10*r
  let Rc := r/30
  let Bc := (P^2)⁻¹/1000
  have hR : 0 < R := by dsimp only [R];positivity
  have hQ : 0 < Q := by
    have : 0 < P := by linarith only [hP]
    dsimp only [Q]
    positivity
  have hRQ : κ*R^2/2=Q := by dsimp only [R,Q];nlinarith only [hScale]
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hId : ‖I*d‖=1 := by rw [norm_mul,norm_I,hd,one_mul]
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by rw [hId];norm_num
  have hDesc : dysonSaddleHessian x u₁ v₁*d^2=(((-1:ℝ)*κ:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg] using hDirection
  have hAsc : dysonSaddleHessian x u₁ v₁*(I*d)^2=(κ:ℂ) := by
    rw [mul_pow,I_sq]
    linear_combination -hDirection
  have hH : ‖dysonSaddleHessian x u₁ v₁‖=κ := by
    have h := congrArg norm hDirection
    simpa only [norm_mul,norm_pow,hd,one_pow,mul_one,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hκ] using h
  have hBand := hBand₁.trans_lt (by norm_num : (1/4:ℝ)<1/2)
  obtain ⟨εW,hεW,hRayW⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hBand
    (Or.inr rfl) hG hSrc hTarget hκ hDesc hdU hR.le hSmall hQ hRQ.ge W hWU
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hWP q)
  obtain ⟨eW,hBindW⟩ := exists_signed_interval_quadratic_ray hκ hR W (stieltjesSpectralPoint u₁ v₁) G d hεW
    (by intro p hp hSmall;exact hRayW p hp (hSmall.trans_eq hRQ))
  obtain ⟨εC,hεC,hRayC⟩ := exists_dyson_band_radial_arm_morse_coordinate x ht hv₁ hMass₁ k₁ hBand
    hG hSrc hTarget hκ hAsc hIdU hR.le hSmall hQ hRQ.ge hα S hDiff.continuous hSU
    (by simpa only [hH] using hSP)
  let c := α*εC
  have hεSq : εC^2=1 := by rcases hεC with h|h <;> rw [h] <;> norm_num
  have hcAbs : |c|=1 := by dsimp only [c];rcases hα with h|h <;> rcases hεC with h'|h' <;> rw [h,h'] <;> norm_num
  have hCBind (s : ℝ) (hs : s ∈ signedClippedOpenInterval κ Rc Bc εC) :
      S (c*s)=dysonMorseRay G (I*d) s := by
    have hSq : (εC*s)^2=s^2 := by rw [mul_pow,hεSq,one_mul]
    have hSmallC : ‖dysonSaddleHessian x u₁ v₁‖*(εC*s)^2/2 ≤ Q := by
      rw [hH,hSq]
      have hPc : 0 ≤ (P^2)⁻¹ := inv_nonneg.mpr (sq_nonneg P)
      exact hs.2.2.trans (by dsimp only [Bc,Q];linarith only [hPc])
    have h := hRayC (εC*s) hs.1 hSmallC
    have hInv : εC*(εC*s)/‖I*d‖=s := by
      rw [hId,div_one]
      calc
        _ = εC^2*s := by ring
        _ = s := by rw [hεSq,one_mul]
    simpa only [c,mul_assoc,hInv] using h
  let τP := fun q : (ℝ×ℝ)×ℝ => τ (dysonRadialPhaseParameter κ q.1.1,(c*q.1.2,q.2))
  have hτP : Measurable τP := hτ.comp (by dsimp only [τP,dysonRadialPhaseParameter];fun_prop)
  have hPhysical := dyson_local_tiny_far_exponential_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ (hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2)) hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    G hG hSrc hTarget d hd hr hκ hDirection hScale hSmall Z hZU hZP τP hτP.aestronglyMeasurable
    (ae_of_all _ fun p => hτB _) e f g
  let KP := dysonLocalTinyFarExponentialKernel x t u₁ v₁ u₂ v₂ G d Z τP e f g
  let K := fun p : ThreeParameterPoint => KP ((p.1,p.2.1),p.2.2)
  let μ₁ := (volume : Measure ℝ).restrict (Icc (-R) R)
  let μ₂ := (volume : Measure ℝ).restrict (Icc (-Rc) Rc ∩ {s : ℝ | κ*s^2/2 ≤ Bc})
  let μ₃ := (volume : Measure ℝ).restrict (Ioi Q)
  have hMP := (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm MeasurableEquiv.prodAssoc
  have hKI : IntegrableOn K (Icc (-R) R ×ˢ ((Icc (-Rc) Rc ∩ {s : ℝ | κ*s^2/2 ≤ Bc}) ×ˢ Ioi Q))
      threeParameterVolume := by
    have h := hMP.integrable_comp_of_integrable hPhysical.1
    change Integrable K (μ₁.prod (μ₂.prod μ₃)) at h
    simpa only [K,KP,μ₁,μ₂,μ₃,R,Rc,Bc,Q,dysonLocalTinyFarQEMeasure,IntegrableOn,
      threeParameterVolume,Measure.prod_restrict] using h
  have hKB : (∫ p in Icc (-R) R ×ˢ ((Icc (-Rc) Rc ∩ {s : ℝ | κ*s^2/2 ≤ Bc}) ×ˢ Ioi Q),
      ‖K p‖ ∂threeParameterVolume) ≤ 100000000000000000000000*(Real.log P)^3 := by
    have hEq := hMP.integral_comp' (fun p => ‖KP p‖)
    change (∫ p,‖K p‖ ∂μ₁.prod (μ₂.prod μ₃))=(∫ p,‖KP p‖ ∂(μ₁.prod μ₂).prod μ₃) at hEq
    have h := hEq.le.trans hPhysical.2
    simpa only [K,KP,μ₁,μ₂,μ₃,R,Rc,Bc,Q,dysonLocalTinyFarQEMeasure,threeParameterVolume,
      Measure.prod_restrict] using h
  have hFM := measurable_dysonLocalPhaseTinyNativeFarExponentialKernel x t u₁ v₁ u₂ v₂ W S hDiff.continuous Z τ hτ e f g
  have hMapM : Measurable (threeParameterMap (dysonRadialPhaseParameter κ) (fun s => (α*εC)*s) id) := by
    unfold threeParameterMap
    exact (show Measurable (dysonRadialPhaseParameter κ) by unfold dysonRadialPhaseParameter;fun_prop).prodMap
      ((show Measurable (fun s : ℝ => (α*εC)*s) by fun_prop).prodMap measurable_id)
  have hM : AEStronglyMeasurable (fun p : ThreeParameterPoint => |κ*p.1| •
      F (threeParameterMap (dysonRadialPhaseParameter κ) (fun s => (α*εC)*s) id p))
      (threeParameterVolume.restrict (morseSignedOpenInterval R eW ×ˢ (signedClippedOpenInterval κ Rc Bc εC ×ˢ Ioi Q))) :=
    ((show Measurable (fun p : ThreeParameterPoint => |κ*p.1|) by fun_prop).smul
      (hFM.comp hMapM)).aestronglyMeasurable
  have hDom (p : ThreeParameterPoint)
      (hp : p ∈ morseSignedOpenInterval R eW ×ˢ (signedClippedOpenInterval κ Rc Bc εC ×ˢ Ioi Q)) :
      ‖|κ*p.1| • F (threeParameterMap (dysonRadialPhaseParameter κ) (fun s => (α*εC)*s) id p)‖ ≤ ‖K p‖ := by
    have hpW := morseSignedOpenInterval_subset_Icc hR.le eW hp.1
    have hpWNe : p.1 ≠ 0 := by cases eW <;> simp only [morseSignedOpenInterval,Bool.false_eq_true,↓reduceIte] at hp <;> linarith only [hp.1.1,hp.1.2]
    have hpC := signedClippedOpenInterval_subset_Icc hεC hp.2.1
    have hpCAbs : |p.2.1| ≤ R := by dsimp only [Rc,R] at hpC ⊢;exact abs_le.mpr ⟨by linarith only [hpC.1,hr],by linarith only [hpC.2,hr]⟩
    have hpCNe : p.2.1 ≠ 0 := by
      intro h
      have hPos := hp.2.1.1
      rw [h,mul_zero] at hPos
      exact (lt_irrefl _ hPos)
    have hcNe : c*p.2.1 ≠ 0 := mul_ne_zero (by intro h;rw [h,abs_zero] at hcAbs;norm_num at hcAbs) hpCNe
    have hVW := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget hdU hSmall
      (abs_le.mpr hpW) hκ (Or.inr rfl) hDesc hpWNe
    have hVC := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget hIdU hSmall
      hpCAbs hκ (Or.inl rfl) (by simpa only [one_mul] using hAsc) hpCNe
    have hSV := deriv_quadratic_ascent_eq_inverse_phase x ht hκ (dysonGraphEdge t x u₁ v₁)
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)) S hDiff hSU hSP hcNe
    have hSC : ‖deriv S (c*p.2.1)‖=‖deriv (dysonMorseRay G (I*d)) p.2.1‖ := by
      rw [hSV,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hκ,abs_mul,hcAbs,one_mul,
        hCBind _ hp.2.1,hVC]
    exact (norm_local_phase_tiny_native_far_quadratic_linear_pullback_eq x t u₁ v₁ u₂ v₂ κ c hκ G d W S Z τ e f g p
      (hBindW _ hp.1) (hCBind _ hp.2.1) hVW hSC).le
  have h := quadratic_linear_phase_triple_integrable_norm_le hκ hR hα hεC eW measurableSet_Ioi F K hKI hKB hM hDom
  simpa only [hRQ,Rc,Bc,J] using h


theorem tiny_clipped_interval_measure_eq_two_signs {κ R B : ℝ} (hR : 0 ≤ R) :
    (volume : Measure ℝ).restrict (Icc (-R) R ∩ {s : ℝ | κ*s^2/2 ≤ B})=
      volume.restrict (signedClippedOpenInterval κ R B (-1))+
        volume.restrict (signedClippedOpenInterval κ R B 1) := by
  let E := {s : ℝ | κ*s^2/2 ≤ B}
  have hE : MeasurableSet E := measurableSet_le (show Measurable (fun s : ℝ => κ*s^2/2) by fun_prop) measurable_const
  have h := congrArg (fun μ : Measure ℝ => μ.restrict E) (localRectangleMeasure_eq_two_signed_intervals hR)
  rw [Measure.restrict_add,Measure.restrict_restrict hE,Measure.restrict_restrict hE,Measure.restrict_restrict hE] at h
  have hL : E ∩ morseSignedOpenInterval R false=signedClippedOpenInterval κ R B (-1) := by
    ext s
    simp only [E,morseSignedOpenInterval,Bool.false_eq_true,↓reduceIte,mem_inter_iff,mem_setOf_eq,mem_Ioo,
      signedClippedOpenInterval,neg_one_mul]
    constructor
    · rintro ⟨hs,hl,hr⟩
      exact ⟨neg_pos.mpr hr,by linarith only [hl],hs⟩
    · rintro ⟨hr,hl,hs⟩
      exact ⟨hs,by linarith only [hl],neg_pos.mp hr⟩
  have hR' : E ∩ morseSignedOpenInterval R true=signedClippedOpenInterval κ R B 1 := by
    ext s
    simp only [E,morseSignedOpenInterval,↓reduceIte,mem_inter_iff,mem_setOf_eq,mem_Ioo,signedClippedOpenInterval,one_mul]
    tauto
  rw [hL,hR'] at h
  simpa only [E,inter_comm] using h

theorem dyson_local_phase_tiny_native_far_exponential_integrable_integral_le {m : ℕ}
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
    (hSrc : G.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (hr : 0 < r) (hκ : 0 < κ)
    (hDirection : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall : 10*r ≤ v₁/6400)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hSU : ∀ s,0 < (S s).im)
    (hSP : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((κ*s^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ q,0 < (Z q).im)
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (τ : ThreeParameterPoint → ℂ) (hτ : Measurable τ) (hτB : ∀ p,‖τ p‖ ≤ 1)
    (e f g : Bool) :
    let F := dysonLocalPhaseTinyNativeFarExponentialKernel x t u₁ v₁ u₂ v₂ W S Z τ e f g
    Integrable F (dysonLocalPhaseTinyNativeFarQEMeasure κ r P) ∧
      (∫ p,‖F p‖ ∂dysonLocalPhaseTinyNativeFarQEMeasure κ r P) ≤
        200000000000000000000000*(Real.log P)^3 := by
  intro F
  let Q := 100*(P^2)⁻¹
  let Bc := (P^2)⁻¹/1000
  let M := fun α : ℝ => ((volume : Measure ℝ).restrict (Ioo 0 Q)).prod
    ((volume.restrict (signedClippedOpenInterval κ (r/30) Bc α)).prod (volume.restrict (Ioi Q)))
  have hArm (α : ℝ) (hα : α=1 ∨ α= -1) :=
    dyson_local_phase_tiny_native_far_exponential_arm_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d hd hr hκ
      hDirection hScale hSmall W hWU hWP S hDiff hSU hSP Z hZU hZP τ hτ hτB hα e f g
  have hI (α : ℝ) (hα : α=1 ∨ α= -1) : Integrable F (M α) := by
    simpa only [M,Q,Bc,F,IntegrableOn,threeParameterVolume,Measure.prod_restrict] using (hArm α hα).1
  have hB (α : ℝ) (hα : α=1 ∨ α= -1) : (∫ p,‖F p‖ ∂M α) ≤
      100000000000000000000000*(Real.log P)^3 := by
    simpa only [M,Q,Bc,F,threeParameterVolume,Measure.prod_restrict] using (hArm α hα).2
  have hMeasure : dysonLocalPhaseTinyNativeFarQEMeasure κ r P=M (-1)+M 1 := by
    unfold dysonLocalPhaseTinyNativeFarQEMeasure
    rw [tiny_clipped_interval_measure_eq_two_signs (show 0 ≤ r/30 by positivity),Measure.add_prod,Measure.prod_add]
  have hL := hI (-1) (Or.inr rfl)
  have hR := hI 1 (Or.inl rfl)
  constructor
  · rw [hMeasure]
    exact integrable_add_measure.mpr ⟨hL,hR⟩
  · rw [hMeasure,integral_add_measure hL.norm hR.norm]
    have hBL := hB (-1) (Or.inr rfl)
    have hBR := hB 1 (Or.inl rfl)
    linarith only [hBL,hBR]



theorem dyson_local_phase_tiny_native_far_exponential_integrable_of_mask_support {m : ℕ}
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
    (hSrc : G.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (hr : 0 < r) (hκ : 0 < κ)
    (hDirection : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall : 10*r ≤ v₁/6400)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hSU : ∀ s,0 < (S s).im)
    (hSP : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((κ*s^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ q,0 < (Z q).im)
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (τ : ThreeParameterPoint → ℂ) (hτ : Measurable τ) (hτB : ∀ p,‖τ p‖ ≤ 1)
    (hSupport : ∀ p : ThreeParameterPoint,
      p ∈ Ioo 0 (100*(P^2)⁻¹) ×ˢ (Icc (-(r/30)) (r/30) ×ˢ Ioi (100*(P^2)⁻¹)) →
      τ p ≠ 0 → κ*p.2.1^2/2 ≤ (P^2)⁻¹/1000)
    (e f g : Bool) :
    let J := Ioo 0 (100*(P^2)⁻¹) ×ˢ (Icc (-(r/30)) (r/30) ×ˢ Ioi (100*(P^2)⁻¹))
    let F := dysonLocalPhaseTinyNativeFarExponentialKernel x t u₁ v₁ u₂ v₂ W S Z τ e f g
    IntegrableOn F J threeParameterVolume ∧ (∫ p in J,‖F p‖ ∂threeParameterVolume) ≤
      200000000000000000000000*(Real.log P)^3 := by
  intro J F
  let Q := 100*(P^2)⁻¹
  let IC := Icc (-(r/30)) (r/30) ∩ {s : ℝ | κ*s^2/2 ≤ (P^2)⁻¹/1000}
  let JC := Ioo 0 Q ×ˢ (IC ×ˢ Ioi Q)
  have h := dyson_local_phase_tiny_native_far_exponential_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d hd hr hκ
    hDirection hScale hSmall W hWU hWP S hDiff hSU hSP Z hZU hZP τ hτ hτB e f g
  have hIC : IntegrableOn F JC threeParameterVolume := by
    simpa only [F,JC,Q,IC,IntegrableOn,threeParameterVolume,dysonLocalPhaseTinyNativeFarQEMeasure,
      Measure.prod_restrict] using h.1
  have hBC : (∫ p in JC,‖F p‖ ∂threeParameterVolume) ≤ 200000000000000000000000*(Real.log P)^3 := by
    simpa only [F,JC,Q,IC,threeParameterVolume,dysonLocalPhaseTinyNativeFarQEMeasure,
      Measure.prod_restrict] using h.2
  have hJ : MeasurableSet J := measurableSet_Ioo.prod (measurableSet_Icc.prod measurableSet_Ioi)
  have hSub : JC ⊆ J := by intro p hp;exact ⟨hp.1,hp.2.1.1,hp.2.2⟩
  have hZero (p : ThreeParameterPoint) (hp : p ∈ J \ JC) : F p=0 := by
    have hτZero : τ p=0 := by
      by_contra hNe
      have hGood := hSupport p hp.1 hNe
      exact hp.2 ⟨hp.1.1,⟨hp.1.2.1,hGood⟩,hp.1.2.2⟩
    simp only [F,dysonLocalPhaseTinyNativeFarExponentialKernel,hτZero,zero_mul]
  refine ⟨hIC.of_ae_diff_eq_zero hJ.nullMeasurableSet (ae_of_all _ fun p hp => hZero p hp),?_⟩
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero hJ hSub (fun p hp => by rw [hZero p hp,norm_zero])]
  exact hBC


end
end AggarwalHuang
