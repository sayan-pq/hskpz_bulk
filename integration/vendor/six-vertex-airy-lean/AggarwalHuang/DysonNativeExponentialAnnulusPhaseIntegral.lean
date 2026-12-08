import AggarwalHuang.DysonMorseLocalDescentAnnulusIntegral
import AggarwalHuang.DysonMorseFarDescentAnnulusIntegral
import AggarwalHuang.DysonSourceExponentialAnnulusFrame
import AggarwalHuang.DysonNativeExponentialGraphTransfer
import AggarwalHuang.DysonMorseRayPhaseJacobian
import AggarwalHuang.ThreeParameterJacobian
import AggarwalHuang.FiniteRadialQuadrantAssembly
import AggarwalHuang.DysonRadialMorseLinearJacobian
import AggarwalHuang.DysonSignedPhaseCycleCore
import AggarwalHuang.NativeAnnulusPhaseAggregation
import AggarwalHuang.NativeAnnulusPhaseArmBounds

/-! # Actual native annuli inherit the physical Morse exponential estimates -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6500000

theorem measurable_dysonNativeExponentialCutPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (Sa Sb : ℝ → ℂ) (hSa : Continuous Sa) (hSb : Continuous Sb)
    (W : C(Ioi (0:ℝ),ℂ)) (sA : ℂ) (τ : ℝ → ℂ) (hτ : Measurable τ) (e f g : Bool) :
    Measurable (dysonNativeExponentialCutPhaseKernel x t a b Sa Sb W sA τ e f g) := by
  have hW := measurable_positiveComplexCurveExtension W sA
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hVa := measurable_deriv Sa
  have hVb := measurable_deriv Sb
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f).measurable
  have hg := (continuous_dysonConjugateIf g).measurable
  have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hp₁ : Measurable (fun p : ThreeParameterPoint => p.1) := measurable_fst
  have hp₂ : Measurable (fun p : ThreeParameterPoint => p.2.1) := measurable_fst.comp measurable_snd
  have hp₃ : Measurable (fun p : ThreeParameterPoint => p.2.2) := measurable_snd.comp measurable_snd
  have hw := he.comp (hW.comp hp₂)
  have hc := hg.comp (hSa.measurable.comp hp₁)
  have hz := hf.comp (hSb.measurable.comp hp₃)
  have hdw := he.comp ((hDa.comp (hW.comp hp₂)).inv)
  have hdc := hg.comp (hVa.comp hp₁)
  have hdz := hf.comp (hVb.comp hp₃)
  have hExp := Complex.continuous_exp.measurable.comp
    ((measurable_const (a := ((((a-b)/t:ℝ):ℂ)))).mul hc)
  have hWeight := (((measurable_const (a := Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ)))).mul
    hExp).mul (hFa.comp hw)).div (hFb.comp hz)
  have hDenom := ((hw.sub hc).mul (hw.sub hz)).mul (hc.sub hz)
  exact (hτ.comp hp₁).mul ((((hdc.mul hdw).mul hdz).mul hWeight).div hDenom)

theorem image_mul_preimage_real {c : ℝ} (hc : c ≠ 0) (T : Set ℝ) :
    (fun q : ℝ => c*q) '' ((fun q : ℝ => c*q) ⁻¹' T)=T := by
  apply image_preimage_eq
  intro q
  exact ⟨q/c,by field_simp⟩

theorem norm_native_exponential_local_annulus_pullback {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u₁ v₁ u₂ v₂ κ cC cZ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (Sa Sb : ℝ → ℂ) (W : C(Ioi (0:ℝ),ℂ)) (τ : ℝ → ℂ) (fW fZ fC : Bool) (p : ThreeParameterPoint)
    (hW : positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) (dysonRadialPhaseParameter κ p.1)=dysonMorseRay G₁ d p.1)
    (hC : Sa (cC*p.2.1)=dysonMorseRay G₁ (I*d) p.2.1)
    (hZ : Sb (cZ*p.2.2)=dysonMorseRay G₂ (I*e) p.2.2)
    (hVW : ‖deriv (dysonMorseRay G₁ d) p.1‖=|κ*p.1| *
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) (dysonMorseRay G₁ d p.1))⁻¹‖)
    (hVC : |cC| * ‖deriv Sa (cC*p.2.1)‖=‖deriv (dysonMorseRay G₁ (I*d)) p.2.1‖)
    (hVZ : |cZ| * ‖deriv Sb (cZ*p.2.2)‖=‖deriv (dysonMorseRay G₂ (I*e)) p.2.2‖) :
    ‖|(κ*p.1)*cC*cZ| • dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb W (stieltjesSpectralPoint u₁ v₁) τ fW fZ fC
        (cC*p.2.1,(dysonRadialPhaseParameter κ p.1,cZ*p.2.2))‖=
      ‖τ (cC*p.2.1)‖*‖dysonLocalDescentTinyAnnulusExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e fW fZ fC
        ((p.1,p.2.1),p.2.2)‖ := by
  simp only [dysonNativeExponentialCutPhaseKernel,dysonLocalDescentTinyAnnulusExponentialKernel,
    hW,hC,hZ,norm_smul,Real.norm_eq_abs,abs_abs,abs_mul,norm_mul,norm_div,←hVC,←hVZ,hVW,norm_dysonConjugateIf]
  ring

theorem norm_native_exponential_far_annulus_pullback {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u₁ v₁ u₂ v₂ cC cZ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (Sa Sb : ℝ → ℂ) (W : C(Ioi (0:ℝ),ℂ)) (τ : ℝ → ℂ) (fW fZ fC : Bool) (p : ThreeParameterPoint)
    (hC : Sa (cC*p.2.1)=dysonMorseRay G₁ (I*d) p.2.1)
    (hZ : Sb (cZ*p.2.2)=dysonMorseRay G₂ (I*e) p.2.2)
    (hVC : |cC| * ‖deriv Sa (cC*p.2.1)‖=‖deriv (dysonMorseRay G₁ (I*d)) p.2.1‖)
    (hVZ : |cZ| * ‖deriv Sb (cZ*p.2.2)‖=‖deriv (dysonMorseRay G₂ (I*e)) p.2.2‖) :
    ‖|cC*cZ| • dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb W (stieltjesSpectralPoint u₁ v₁) τ fW fZ fC
        (cC*p.2.1,(p.1,cZ*p.2.2))‖=
      ‖τ (cC*p.2.1)‖*‖dysonTinyAnnulusFarDescentExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e W fW fZ fC
        ((p.2.1,p.2.2),p.1)‖ := by
  simp only [dysonNativeExponentialCutPhaseKernel,dysonTinyAnnulusFarDescentExponentialKernel,
    hC,hZ,norm_smul,Real.norm_eq_abs,abs_abs,abs_mul,norm_mul,norm_div,←hVC,←hVZ,norm_dysonConjugateIf]
  ring

def annulusInnerPhaseCell (Q : ℝ) (isLocal : Bool) : Set ℝ := if isLocal then Ioo 0 Q else Ioi Q

def annulusInnerPhysicalCell (r Q : ℝ) (isLocal : Bool) : Set ℝ :=
  if isLocal then Icc (-(10*r)) (10*r) else Ioi Q

def annulusInnerCoordinate (κ : ℝ) (isLocal : Bool) : ℝ → ℝ :=
  if isLocal then dysonRadialPhaseParameter κ else id

def annulusPhysicalExponentialKernel {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u₁ v₁ u₂ v₂ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (W : C(Ioi (0:ℝ),ℂ)) (fW fZ fC isLocal : Bool) (p : ThreeParameterPoint) : ℂ :=
  if isLocal then dysonLocalDescentTinyAnnulusExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e fW fZ fC ((p.1,p.2.1),p.2.2)
  else dysonTinyAnnulusFarDescentExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e W fW fZ fC ((p.2.1,p.2.2),p.1)

theorem dyson_annulus_native_arm_transfer_of_physical_integrability {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ κ r ε B αC αZ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| < 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| < 1/2)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : closedBall 0 (v₁/1600) ⊆ G₁.target) (hTarget₂ : closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (he : ‖e‖ ≤ (8/7:ℝ)) (hκ : 0 < κ) (hr : 0 < r) (hε : 0 < ε)
    (hD₁ : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ)) (hD₂ : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (hScale : κ*r^2/2=ε) (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (Sa Sb : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDiffB : Differentiable ℝ Sb)
    (hUA : ∀ s,0 < (Sa s).im) (hUB : ∀ s,0 < (Sb s).im)
    (hPA : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hPB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ))
    (TC TZ : Set ℝ) (hTC : MeasurableSet TC) (hTZ : MeasurableSet TZ)
    (hαC : αC=1 ∨ αC= -1) (hαZ : αZ=1 ∨ αZ= -1)
    (hCore : ∀ s ∈ TC,0 < αC*s ∧ |s| ≤ r/30)
    (hOuter : ∀ s ∈ TZ,0 < αZ*s ∧ ε ≤ ‖dysonSaddleHessian x u₂ v₂‖*s^2/2 ∧
      ‖dysonSaddleHessian x u₂ v₂‖*s^2/2 ≤ 100*ε)
    (τ : ℝ → ℂ) (hτ : Measurable τ) (hτB : ∀ s,‖τ s‖ ≤ 1) (fW fZ fC isLocal : Bool)
    (hPhysical : IntegrableOn (annulusPhysicalExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e W fW fZ fC isLocal)
      (annulusInnerPhysicalCell r (100*ε) isLocal ×ˢ (Icc (-(r/30)) (r/30) ×ˢ
        (Icc (-(10*r)) (10*r) ∩ {q : ℝ | r ≤ |q|}))) threeParameterVolume)
    (hBound : (∫ p in annulusInnerPhysicalCell r (100*ε) isLocal ×ˢ (Icc (-(r/30)) (r/30) ×ˢ
        (Icc (-(10*r)) (10*r) ∩ {q : ℝ | r ≤ |q|})),
      ‖annulusPhysicalExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e W fW fZ fC isLocal p‖ ∂threeParameterVolume) ≤ B) :
    let K := dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      Sa Sb W (stieltjesSpectralPoint u₁ v₁) τ fW fZ fC
    let μ := ((volume : Measure ℝ).restrict TC).prod
      ((volume.restrict (annulusInnerPhaseCell (100*ε) isLocal)).prod (volume.restrict TZ))
    Integrable K μ ∧ (∫ p,‖K p‖ ∂μ) ≤ B := by
  intro K μ
  let Q := 100*ε
  let R := 10*r
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hR : 0 < R := by dsimp only [R];positivity
  have hRQ : κ*R^2/2=Q := by dsimp only [R,Q];nlinarith only [hScale]
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hId : ‖I*d‖=1 := by rw [norm_mul,norm_I,hd,one_mul]
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by rw [hId];norm_num
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hAscA : dysonSaddleHessian x u₁ v₁*(I*d)^2=(κ:ℂ) := by rw [mul_pow,I_sq];linear_combination -hD₁
  have hAscB : dysonSaddleHessian x u₂ v₂*(I*e)^2=(κ:ℂ) := by rw [mul_pow,I_sq];linear_combination -hD₂
  have hHa : ‖dysonSaddleHessian x u₁ v₁‖=κ := by
    have h := congrArg norm hD₁
    simpa only [norm_mul,norm_pow,hd,one_pow,mul_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ] using h
  have hHbRel : ‖dysonSaddleHessian x u₂ v₂‖*‖I*e‖^2=κ := dysonHessian_norm_mul_direction_norm_sq hκ.le hAscB
  obtain ⟨cC,hcC,hcCAbs,hCJ⟩ := exists_dyson_band_radial_arm_morse_linear_jacobian x ht hv₁ hMass₁ k₁ hBand₁
    G₁ hG₁ hSrc₁ hTarget₁ hκ hAscA hIdU hR.le hSmall₁ hQ hRQ.ge hαC Sa hDiffA hUA hPA
  obtain ⟨cZ,hcZ,hcZAbs,hZJ⟩ := exists_dyson_band_radial_arm_morse_linear_jacobian x ht hv₂ hMass₂ k₂ hBand₂
    G₂ hG₂ hSrc₂ hTarget₂ hκ hAscB hIeU hR.le hSmall₂ hQ hRQ.ge hαZ Sb hDiffB hUB hPB
  have hcCOne : |cC|=1 := hcCAbs.trans hId
  let SC := (fun s : ℝ => cC*s) ⁻¹' TC
  let SZ := (fun s : ℝ => cZ*s) ⁻¹' TZ
  have hCoreData (s : ℝ) (hs : s ∈ SC) : Sa (cC*s)=dysonMorseRay G₁ (I*d) s ∧ |s| ≤ r/30 ∧
      |cC| * ‖deriv Sa (cC*s)‖=‖deriv (dysonMorseRay G₁ (I*d)) s‖ := by
    have hC := hCore (cC*s) hs
    have hSmall : ‖dysonSaddleHessian x u₁ v₁‖*(cC*s)^2/2 ≤ Q := by
      rw [hHa]
      have hSq : (cC*s)^2 ≤ (r/30)^2 := by simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg (cC*s)) (by positivity : 0 ≤ r/30)).mpr hC.2
      have h := mul_le_mul_of_nonneg_left hSq hκ.le
      dsimp only [Q]
      nlinarith only [h,hScale,hε]
    have h := hCJ s hC.1 hSmall
    refine ⟨h.1,?_,h.2.2⟩
    simpa only [abs_mul,hcCOne,one_mul] using hC.2
  have hOuterData (s : ℝ) (hs : s ∈ SZ) : Sb (cZ*s)=dysonMorseRay G₂ (I*e) s ∧
      (r ≤ |s| ∧ |s| ≤ R) ∧ |cZ| * ‖deriv Sb (cZ*s)‖=‖deriv (dysonMorseRay G₂ (I*e)) s‖ := by
    have hZ := hOuter (cZ*s) hs
    have h := hZJ s hZ.1 hZ.2.2
    have hPhaseScale : ‖dysonSaddleHessian x u₂ v₂‖*(cZ*s)^2/2=κ*s^2/2 := by
      have hcZSq : cZ^2=‖I*e‖^2 := by rw [←sq_abs cZ,hcZAbs]
      calc
        _ = (‖dysonSaddleHessian x u₂ v₂‖*cZ^2)*s^2/2 := by ring
        _ = _ := by rw [hcZSq,hHbRel]
    have hLower : r ≤ |s| := by
      have hB := hZ.2.1
      rw [hPhaseScale,←hScale] at hB
      apply (sq_le_sq₀ hr.le (abs_nonneg s)).mp
      rw [sq_abs]
      nlinarith only [hB,hκ]
    exact ⟨h.1,⟨hLower,h.2.1⟩,h.2.2⟩
  obtain ⟨εW,hεW,hRayW⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hBand₁
    (Or.inr rfl) hG₁ hSrc₁ hTarget₁ hκ (by simpa only [neg_one_mul,Complex.ofReal_neg] using hD₁)
    hdU hR.le hSmall₁ hQ hRQ.ge W hWU
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hWP q)
  obtain ⟨eW,hWBind⟩ := exists_signed_interval_quadratic_ray hκ hR W (stieltjesSpectralPoint u₁ v₁) G₁ d hεW
    (by intro s hs hSmall;exact hRayW s hs (hSmall.trans_eq hRQ))
  let S₁ := if isLocal then morseSignedOpenInterval R eW else Ioi Q
  let Q₁ := annulusInnerCoordinate κ isLocal
  let D₁ := fun s : ℝ => if isLocal then κ*s else 1
  let F := fun p : ThreeParameterPoint => K (p.2.1,(p.1,p.2.2))
  let KP := annulusPhysicalExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e W fW fZ fC isLocal
  let SP := S₁ ×ˢ (SC ×ˢ SZ)
  have hS₁ : MeasurableSet S₁ := by cases isLocal;exact measurableSet_Ioi;exact measurableSet_morseSignedOpenInterval R eW
  have hSC : MeasurableSet SC := hTC.preimage (show Measurable (fun s : ℝ => cC*s) by fun_prop)
  have hSZ : MeasurableSet SZ := hTZ.preimage (show Measurable (fun s : ℝ => cZ*s) by fun_prop)
  have hSub : SP ⊆ annulusInnerPhysicalCell r Q isLocal ×ˢ (Icc (-(r/30)) (r/30) ×ˢ
      (Icc (-R) R ∩ {q : ℝ | r ≤ |q|})) := by
    intro p hp
    have hC := hCoreData p.2.1 hp.2.1
    have hZ := hOuterData p.2.2 hp.2.2
    refine ⟨?_,abs_le.mp hC.2.1,⟨abs_le.mp hZ.2.1.2,hZ.2.1.1⟩⟩
    cases isLocal
    · exact hp.1
    · exact morseSignedOpenInterval_subset_Icc hR.le eW hp.1
  have hPI : IntegrableOn KP SP threeParameterVolume := hPhysical.mono_set hSub
  have hPB : (∫ p in SP,‖KP p‖ ∂threeParameterVolume) ≤ B :=
    (setIntegral_mono_set hPhysical.norm (ae_of_all _ fun p => norm_nonneg (KP p)) (ae_of_all _ fun _ hmem => hSub hmem)).trans hBound
  have hQ₁M : Measurable Q₁ := by
    cases isLocal
    · exact measurable_id
    · change Measurable (dysonRadialPhaseParameter κ)
      unfold dysonRadialPhaseParameter
      fun_prop
  have hMapM : Measurable (threeParameterMap Q₁ (fun s => cC*s) (fun s => cZ*s)) :=
    hQ₁M.prodMap ((show Measurable (fun s : ℝ => cC*s) by fun_prop).prodMap
      (show Measurable (fun s : ℝ => cZ*s) by fun_prop))
  have hFM : Measurable F := by
    have hK := measurable_dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb hDiffA.continuous hDiffB.continuous W
      (stieltjesSpectralPoint u₁ v₁) τ hτ fW fZ fC
    exact hK.comp (show Measurable (fun p : ThreeParameterPoint => (p.2.1,(p.1,p.2.2))) by fun_prop)
  have hM : AEStronglyMeasurable (fun p : ThreeParameterPoint => |D₁ p.1*cC*cZ| •
      F (threeParameterMap Q₁ (fun s => cC*s) (fun s => cZ*s) p)) (threeParameterVolume.restrict SP) :=
    ((show Measurable (fun p : ThreeParameterPoint => |D₁ p.1*cC*cZ|) by
        cases isLocal <;> simp only [D₁,Bool.false_eq_true,↓reduceIte] <;> fun_prop).smul
      (hFM.comp hMapM)).aestronglyMeasurable
  have hDom (p : ThreeParameterPoint) (hp : p ∈ SP) :
      ‖|D₁ p.1*cC*cZ| • F (threeParameterMap Q₁ (fun s => cC*s) (fun s => cZ*s) p)‖ ≤ ‖KP p‖ := by
    have hC := hCoreData p.2.1 hp.2.1
    have hZ := hOuterData p.2.2 hp.2.2
    cases isLocal
    · have hEq := norm_native_exponential_far_annulus_pullback x t u₁ v₁ u₂ v₂ cC cZ G₁ G₂ d e Sa Sb W τ fW fZ fC p
        hC.1 hZ.1 hC.2.2 hZ.2.2
      have hLe := mul_le_of_le_one_left (norm_nonneg (KP p)) (hτB (cC*p.2.1))
      simpa only [D₁,F,Q₁,annulusInnerCoordinate,threeParameterMap,Bool.false_eq_true,↓reduceIte,one_mul,id_eq] using! hEq.le.trans hLe
    · have hp₁ := morseSignedOpenInterval_subset_Icc hR.le eW hp.1
      have hpNe : p.1 ≠ 0 := by
        have hPos := (morseSignedOpenInterval_parameter_bounds eW hp.1).1
        intro hz
        rw [hz,mul_zero] at hPos
        exact (lt_irrefl _ hPos)
      have hV := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁
        (abs_le.mpr hp₁) hκ (Or.inr rfl) (by simpa only [neg_one_mul,Complex.ofReal_neg] using hD₁) hpNe
      have hV' : ‖deriv (dysonMorseRay G₁ d) p.1‖=|κ*p.1| *
          ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) (dysonMorseRay G₁ d p.1))⁻¹‖ := by
        simpa only [abs_mul,abs_of_pos hκ] using hV
      have hEq := norm_native_exponential_local_annulus_pullback x t u₁ v₁ u₂ v₂ κ cC cZ G₁ G₂ d e Sa Sb W τ fW fZ fC p
        (hWBind _ hp.1) hC.1 hZ.1 hV' hC.2.2 hZ.2.2
      have hLe := mul_le_of_le_one_left (norm_nonneg (KP p)) (hτB (cC*p.2.1))
      simpa only [D₁,F,Q₁,annulusInnerCoordinate,threeParameterMap,Bool.false_eq_true,↓reduceIte,one_mul,id_eq] using! hEq.le.trans hLe
  have hD₁ (p : ℝ) (_hp : p ∈ S₁) : HasDerivAt Q₁ (D₁ p) p := by
    cases isLocal
    · exact hasDerivAt_id p
    · exact hasDerivAt_dysonRadialPhaseParameter κ p
  have hI₁ : InjOn Q₁ S₁ := by cases isLocal;exact injOn_id _;exact injOn_dysonRadialPhaseParameter_signed hκ eW
  have h := threeParameter_image_integrable_norm_le_of_dom Q₁ (fun s => cC*s) (fun s => cZ*s)
    D₁ (fun _ => cC) (fun _ => cZ) hS₁ hSC hSZ hD₁
    (fun s _ => by simpa only [mul_one,id_eq] using (hasDerivAt_id s).const_mul cC)
    (fun s _ => by simpa only [mul_one,id_eq] using (hasDerivAt_id s).const_mul cZ)
    hI₁ (fun _ _ _ _ heq => mul_left_cancel₀ hcC heq) (fun _ _ _ _ heq => mul_left_cancel₀ hcZ heq)
    F KP hPI hPB hM hDom
  have hImage₁ : Q₁ '' S₁=annulusInnerPhaseCell Q isLocal := by
    cases isLocal
    · exact image_id _
    · simpa only [Q₁,S₁,annulusInnerCoordinate,annulusInnerPhaseCell,↓reduceIte,hRQ] using image_dysonRadialPhaseParameter_signed hκ hR eW
  rw [hImage₁,image_mul_preimage_real hcC,image_mul_preimage_real hcZ] at h
  let μG := (volume : Measure ℝ).restrict (annulusInnerPhaseCell Q isLocal)
  let μC := (volume : Measure ℝ).restrict TC
  let μZ := (volume : Measure ℝ).restrict TZ
  have hFI : Integrable F (μG.prod (μC.prod μZ)) := by
    simpa only [μG,μC,μZ,IntegrableOn,threeParameterVolume,Measure.prod_restrict] using h.1
  have hFB : (∫ p,‖F p‖ ∂μG.prod (μC.prod μZ)) ≤ B := by
    simpa only [μG,μC,μZ,threeParameterVolume,Measure.prod_restrict] using h.2
  have hMP := measurePreserving_swapFirstTwoRealCoordinates μC μG μZ
  have hKI : Integrable K (μC.prod (μG.prod μZ)) := by
    apply (hMP.integrable_comp_of_integrable hFI).congr
    exact ae_of_all _ fun p => by rcases p with ⟨s,q,z⟩;rfl
  have hKB : (∫ p,‖K p‖ ∂μC.prod (μG.prod μZ)) ≤ B := by
    calc
      _ = ∫ p,‖F (swapFirstTwoRealCoordinates p)‖ ∂μC.prod (μG.prod μZ) :=
        integral_congr_ae (ae_of_all _ fun p => by rcases p with ⟨s,q,z⟩;rfl)
      _ = ∫ p,‖F p‖ ∂μG.prod (μC.prod μZ) := hMP.integral_comp' (fun p => ‖F p‖)
      _ ≤ B := hFB
  exact ⟨hKI,hKB⟩

end
end AggarwalHuang
