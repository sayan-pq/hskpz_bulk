import AggarwalHuang.CompactCoreCapCauchyProductIntegral
import AggarwalHuang.DysonCapCoreSinglePoleDomination
import AggarwalHuang.DysonActualFarRightFirstCapNativeLimit
import AggarwalHuang.DysonRadialEndpointPolynomialGrowth

/-! # Both slots and both real ends of an actual closing cap against a compact radial core -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6000000

theorem dyson_cap_compact_core_native_mass_tendsto_zero_of_cauchy_products {m : ℕ}
    (x : Fin (m+1) → ℝ) {t a b ue ve A R : ℝ} (ht : 0 < t) (hab : b ≤ a) (hve : 0 < ve)
    (hSource : ∀ i,|x i| ≤ A)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume) (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume) (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (Se : ℝ → ℂ) (hSe : Continuous Se) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ue ve) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x ue ve) x (stieltjesSpectralPoint ue ve)+
        ((‖dysonSaddleHessian x ue ve‖*r^2/2:ℝ):ℂ))
    (hSeLeft : Tendsto (fun r => (Se r).re) atBot atBot)
    (hSeRight : Tendsto (fun r => (Se r).re) atTop atTop)
    (S : ℝ → ℂ) (hSD : Differentiable ℝ S) (hSU : ∀ r,0 < (S r).im)
    (cR cL : ℝ → ℝ) (capLeft first e f : Bool)
    (hLines : ∀ᶠ T in atTop,
      cL T < (Se (if capLeft then -T else T)).re ∧ (Se (if capLeft then -T else T)).re < cR T ∧
      ∀ r ∈ Icc (-R) R,cL T < (S r).re ∧ (S r).re < cR T)
    (hIA : Integrable (dysonGraphColoredGaussianSinglePoleNativeProduct x t a (if first then a else b) GA S false f)
      ((volume : Measure ℝ).prod (volume.restrict (Icc (-R) R))))
    (hIB : Integrable (dysonGraphColoredGaussianSinglePoleNativeProduct x t b (if first then a else b) GB S false f)
      ((volume : Measure ℝ).prod (volume.restrict (Icc (-R) R))))
    (hOffA : ∀ᵐ r ∂volume,(GA.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re)
    (hOffB : ∀ᵐ r ∂volume,(GB.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re) :
    let Z := fun T => Se (if capLeft then -T else T)
    let μ := fun T => (volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (Icc (-R) R))
    let F := fun T => (if first then dysonCombinedFirstVerticalCapKernel else dysonCombinedSecondVerticalCapKernel)
      x GA GB t a b (cR T) (cL T) (Z T).re S e f
    (∀ᶠ T in atTop,Integrable (F T) (μ T)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂μ T) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ p,F T p ∂μ T) atTop (𝓝 0) := by
  intro Z μ F
  let E := if first then a else b
  let Den := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let J := Icc (-R) R
  let ν := (volume : Measure ℝ).restrict J
  obtain ⟨BS,hBS⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hSD.continuous.continuousOn
  obtain ⟨M0,hM0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    ((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E).continuous.comp hSD.continuous).continuousOn
  let M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hDenM (r : ℝ) (hr : r ∈ J) : ‖Den (dysonConjugateIf f (S r))‖ ≤ M := by
    have hNorm : ‖Den (dysonConjugateIf f (S r))‖=‖Den (S r)‖ := by
      cases f <;> simp only [Den,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
        gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj]
    rw [hNorm]
    exact (hM0 r hr).trans (le_max_left _ _)
  have hDenNe (r : ℝ) (hr : r ∈ J) : Den (dysonConjugateIf f (S r)) ≠ 0 :=
    gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E _ (fun i he => by
      have hI : (dysonConjugateIf f (S r)).im ≠ 0 := by
        cases f <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_im,neg_ne_zero] using (hSU r).ne'
      exact hI (by rw [he];exact Complex.ofReal_im _))
  let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
  let K0 := dysonCapCoreSinglePoleConstant t a b BA BB
  have hK0 : 0 ≤ K0 := by dsimp only [K0,dysonCapCoreSinglePoleConstant];positivity
  let N := (K0+K0*M)*(∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a E GA S false f p‖
      ∂(volume : Measure ℝ).prod ν)+(K0+K0*M)*(∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t b E GB S false f p‖
      ∂(volume : Measure ℝ).prod ν)
  have hN : 0 ≤ N := by
    have hNA : 0 ≤ ∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a E GA S false f p‖ ∂(volume : Measure ℝ).prod ν := integral_nonneg (fun _ => norm_nonneg _)
    have hNB : 0 ≤ ∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t b E GB S false f p‖ ∂(volume : Measure ℝ).prod ν := integral_nonneg (fun _ => norm_nonneg _)
    dsimp only [N]
    positivity
  obtain ⟨_,_,hL,hHeight,_⟩ := dyson_radial_endpoint_real_growth_controls_parameter x ht hve A hSource
    Se hSe hSeU hSeP capLeft
  let L := fun T => |(Z T).re|
  change Tendsto L atTop atTop at hL
  change Tendsto (fun T => (Z T).im) atTop (𝓝 0) at hHeight
  have hSign : ∀ᶠ T in atTop,if capLeft then (Z T).re ≤ 0 else 0 ≤ (Z T).re := by
    cases capLeft
    · exact hSeRight.eventually_ge_atTop 0
    · exact (hSeLeft.comp tendsto_neg_atTop_atBot).eventually_le_atBot 0
  have hData : ∀ᶠ T in atTop,Integrable (F T) (μ T) ∧ (∫ p,‖F T p‖ ∂μ T) ≤ 4*C/(L T)^2*N := by
    filter_upwards [hLines,hSign,hHeight.eventually_le_const (by norm_num : (0:ℝ)<1),
      hL.eventually_ge_atTop 4,hL.eventually_ge_atTop (A+1),hL.eventually_ge_atTop (2*|a|),hL.eventually_ge_atTop (2*|b|),
      hL.eventually_ge_atTop (2*BA+2),hL.eventually_ge_atTop (2*BB+2),hL.eventually_ge_atTop (2*BS)]
      with T hLinesT hSignT hThin hL4 hSourceFar hFarA hFarB hGraphA hGraphB hFarS
    have hLT : 0 < L T := by linarith only [hL4]
    have hH : 0 ≤ (Z T).im := (hSeU _).le
    let K := fun p : ℝ×ℝ => dysonConjugateIf e I*
      (if first then dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T)
          (dysonConjugateIf e (((Z T).re:ℂ)+(p.1:ℂ)*I)) (dysonConjugateIf f (S p.2))
        else dysonCovarianceCombinedCrossOuterKernel x GA GB t a b (cR T) (cL T)
          (dysonConjugateIf f (S p.2)) (dysonConjugateIf e (((Z T).re:ℂ)+(p.1:ℂ)*I)))
    have hFEq : (fun p : ℝ×ℝ => dysonConjugateIf f (deriv S p.2)*K p)=F T := by
      funext p
      cases first <;> simp only [F,K,dysonCombinedFirstVerticalCapKernel,dysonCombinedSecondVerticalCapKernel,
        Bool.false_eq_true,if_false,if_true]
      all_goals ring
    have hFM : AEStronglyMeasurable (fun p : ℝ×ℝ => dysonConjugateIf f (deriv S p.2)*K p) (μ T) := by
      rw [hFEq]
      exact (measurable_dysonCombinedVerticalCapKernel x GA GB t a b (cR T) (cL T) (Z T).re S hSD.continuous e f first).aestronglyMeasurable
    have hAE : ∀ᵐ p : ℝ×ℝ ∂μ T,p.1 ∈ Icc 0 (Z T).im ∧ p.2 ∈ J :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
    have hOFA : ∀ᵐ p : ℝ×ℝ ∂μ T,(GA.path (dysonConjugateIf f (S p.2)).im).re ≠ (dysonConjugateIf f (S p.2)).re :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hOffA)
    have hOFB : ∀ᵐ p : ℝ×ℝ ∂μ T,(GB.path (dysonConjugateIf f (S p.2)).im).re ≠ (dysonConjugateIf f (S p.2)).re :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hOffB)
    have hPoint : ∀ᵐ p : ℝ×ℝ ∂μ T,
        ‖K p‖ ≤ (4*C/(L T)^2)*(K0*‖(Den (dysonConjugateIf f (S p.2)))⁻¹‖*
          (gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a (dysonConjugateIf f (S p.2))+
            gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b (dysonConjugateIf f (S p.2)))+
          K0*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a (dysonConjugateIf f (S p.2))+
          K0*gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b (dysonConjugateIf f (S p.2))) := by
      filter_upwards [hAE,hOFA,hOFB] with p hp hOffAP hOffBP
      let cap := dysonConjugateIf e (((Z T).re:ℂ)+(p.1:ℂ)*I)
      let z := dysonConjugateIf f (S p.2)
      have hCR : cap.re=(Z T).re := by cases e <;> simp [cap,dysonConjugateIf]
      have hZR : z.re=(S p.2).re := by cases f <;> simp [z,dysonConjugateIf]
      have hAbs : |cap.re|=L T := by rw [hCR]
      have hSourceGap (i : Fin (m+1)) : 1 ≤ |cap.re-x i| := by
        have h := abs_add_le (cap.re-x i) (x i)
        rw [sub_add_cancel,hAbs] at h
        linarith only [h,hSourceFar,hSource i]
      have hCapNodes (i : Fin (m+1)) : cap ≠ (x i:ℂ) := by
        intro he
        have h := hSourceGap i
        simp only [he,Complex.ofReal_re,sub_self,abs_zero] at h
        linarith only [h]
      have hZNodes (i : Fin (m+1)) : z ≠ (x i:ℂ) := by
        have hI : z.im ≠ 0 := by
          cases f <;> simpa only [z,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_im,neg_ne_zero] using (hSU p.2).ne'
        intro he
        exact hI (by rw [he];exact Complex.ofReal_im _)
      have hSA : if capLeft then cap.re ≤ (GA.path cap.im).re else (GA.path cap.im).re < cap.re := by
        cases capLeft
        · change (GA.path cap.im).re < cap.re
          have hCap0 : 0 ≤ cap.re := by simpa only [hCR,Bool.false_eq_true,Bool.true_eq,ite_false,ite_true] using hSignT
          have hCapL : cap.re=L T := by rw [←hAbs,abs_of_nonneg hCap0]
          have h := (abs_le.mp (hBA cap.im)).2
          linarith only [hGraphA,h,hCapL,hLT]
        · change cap.re ≤ (GA.path cap.im).re
          have hCap0 : cap.re ≤ 0 := by simpa only [hCR,Bool.false_eq_true,Bool.true_eq,ite_false,ite_true] using hSignT
          have hCapL : cap.re= -L T := by rw [←hAbs,abs_of_nonpos hCap0,neg_neg]
          have h := (abs_le.mp (hBA cap.im)).1
          linarith only [hGraphA,h,hCapL,hLT]
      have hSB : if capLeft then cap.re ≤ (GB.path cap.im).re else (GB.path cap.im).re < cap.re := by
        cases capLeft
        · change (GB.path cap.im).re < cap.re
          have hCap0 : 0 ≤ cap.re := by simpa only [hCR,Bool.false_eq_true,Bool.true_eq,ite_false,ite_true] using hSignT
          have hCapL : cap.re=L T := by rw [←hAbs,abs_of_nonneg hCap0]
          have h := (abs_le.mp (hBB cap.im)).2
          linarith only [hGraphB,h,hCapL,hLT]
        · change cap.re ≤ (GB.path cap.im).re
          have hCap0 : cap.re ≤ 0 := by simpa only [hCR,Bool.false_eq_true,Bool.true_eq,ite_false,ite_true] using hSignT
          have hCapL : cap.re= -L T := by rw [←hAbs,abs_of_nonpos hCap0,neg_neg]
          have h := (abs_le.mp (hBB cap.im)).1
          linarith only [hGraphB,h,hCapL,hLT]
      have hCS : if capLeft then cap.re ≤ 0 else 0 ≤ cap.re := by simpa only [hCR] using hSignT
      have hExtA : BA+L T/2 ≤ |cap.re| := by rw [hAbs];linarith only [hGraphA]
      have hExtB : BB+L T/2 ≤ |cap.re| := by rw [hAbs];linarith only [hGraphB]
      have hGap : L T/2 ≤ ‖cap-z‖ := by
        have hZAbs : |z.re| ≤ BS := by rw [hZR];exact (Complex.abs_re_le_norm _).trans (hBS p.2 hp.2)
        have h := abs_sub_abs_le_abs_sub cap.re z.re
        rw [hAbs] at h
        have hReal : L T/2 ≤ |(cap-z).re| := by simp only [Complex.sub_re];linarith only [h,hZAbs,hFarS]
        exact hReal.trans (Complex.abs_re_le_norm _)
      have hInvCap (E0 : ℝ) (hFarE : 2*|E0| ≤ L T) :
          ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E0 cap)⁻¹‖ ≤ 1 := by
        have hY : |p.1| ≤ 1 := (abs_of_nonneg hp.1.1).trans_le (hp.1.2.trans hThin)
        have hBase (w : ℝ) (hw : |w| ≤ 1) := norm_inverse_gaussian_dyson_far_vertical_strip_le x ht E0 (Z T).re A w
          hSource hSourceFar hFarE hL4 hw
        have hGauss : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E0 cap)⁻¹‖ ≤
            Real.exp (-((Z T).re)^2/(16*t)) := by
          cases e
          · simpa only [cap,dysonConjugateIf,Bool.false_eq_true,if_false,verticalLinePoint] using hBase p.1 hY
          · simpa only [cap,dysonConjugateIf,if_true,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
              Complex.ofReal_neg,map_neg,neg_mul,mul_neg,verticalLinePoint] using hBase (-p.1) (by simpa only [abs_neg] using hY)
        exact hGauss.trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      have hBound := norm_dyson_combined_cap_core_le_singlePole_majorant x ht hab hLT GA GB hBA hVA hMA hBB hVB hMB
        (cR T) (cL T) cap z capLeft first hCapNodes hZNodes hSA hSB hCS
        (by simpa only [hCR] using hLinesT.2.1) (by simpa only [hZR] using (hLinesT.2.2 p.2 hp.2).2)
        (by simpa only [hCR] using hLinesT.1) (by simpa only [hZR] using (hLinesT.2.2 p.2 hp.2).1)
        hExtA hExtB hGap hOffAP hOffBP (hInvCap a hFarA) (hInvCap b hFarB)
      simpa only [K,norm_mul,norm_dysonConjugateIf,norm_I,one_mul,E,Den,C,K0,cap,z] using hBound
    obtain ⟨hI,hBnd⟩ := compact_core_cap_cauchy_product_integrable_integral_norm_le x t a b E GA GB S J
      measurableSet_Icc f hH (show 0 ≤ 4*C/(L T)^2 by positivity) hK0 hK0 hIA hIB hDenNe hDenM K hFM hPoint
    rw [hFEq] at hI hBnd
    refine ⟨hI,hBnd.trans ?_⟩
    change (Z T).im*(4*C/(L T)^2)*N ≤ 4*C/(L T)^2*N
    have h := mul_le_mul_of_nonneg_right hThin (mul_nonneg (show 0 ≤ 4*C/(L T)^2 by positivity) hN)
    nlinarith only [h]
  have hLimit : Tendsto (fun T => 4*C/(L T)^2*N) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hL).pow 2).const_mul (4*C*N)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun T => by
      dsimp only [Function.comp_apply]
      simp only [div_eq_mul_inv,inv_pow]
      ring

  exact ⟨hData.mono fun _ h => h.1,
    squeeze_zero' (Eventually.of_forall fun T => integral_nonneg (fun _ => norm_nonneg _)) (hData.mono fun _ h => h.2) hLimit,
    squeeze_zero_norm' (hData.mono fun T h => (norm_integral_le_integral_norm _).trans h.2) hLimit⟩

end
end AggarwalHuang
