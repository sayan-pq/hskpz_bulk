import AggarwalHuang.DysonExponentialCoreAnnulusGeometry
import AggarwalHuang.DysonMorseTinyAscentSinglePoleMass
import AggarwalHuang.DysonLocalExponentialGaussianWeight
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds

/-! # The true local-descent, tiny-core, foreign-annulus exponential integral -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6500000

def dysonLocalDescentTinyAnnulusMeasure (r : ℝ) : Measure ((ℝ×ℝ)×ℝ) :=
  (((volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))).prod
    (volume.restrict (Icc (-(r/30)) (r/30)))).prod
      (volume.restrict (Icc (-(10*r)) (10*r) ∩ {q : ℝ | r ≤ |q|}))

def dysonLocalDescentTinyAnnulusExponentialKernel {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u₁ v₁ u₂ v₂ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (fW fZ fC : Bool) (p : (ℝ×ℝ)×ℝ) : ℂ :=
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let W := dysonMorseRay G₁ d
  let C := dysonMorseRay G₁ (I*d)
  let Z := dysonMorseRay G₂ (I*e)
  let w := dysonConjugateIf fW (W p.1.1)
  let c := dysonConjugateIf fC (C p.1.2)
  let z := dysonConjugateIf fZ (Z p.2)
  let B := Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z
  dysonConjugateIf fW (deriv W p.1.1)*dysonConjugateIf fC (deriv C p.1.2)*
    dysonConjugateIf fZ (deriv Z p.2)*B/((w-c)*(w-z)*(c-z))

theorem dysonMorse_local_descent_annulus_exponential_integrable_bound {m : ℕ}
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
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hr : 0 < r) (hκ : 0 < κ)
    (hD₁ : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hD₂ : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹)
    (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r/100)
    (fW fZ fC : Bool) :
    Integrable (dysonLocalDescentTinyAnnulusExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e fW fZ fC)
      (dysonLocalDescentTinyAnnulusMeasure r) ∧
      (∫ p,‖dysonLocalDescentTinyAnnulusExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e fW fZ fC p‖
        ∂dysonLocalDescentTinyAnnulusMeasure r) ≤ (10^13:ℝ) := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let J := Icc (-(10*r)) (10*r)
  let IC := Icc (-(r/30)) (r/30)
  let IZ := J ∩ {q : ℝ | r ≤ |q|}
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ).restrict IC
  let ρ := (volume : Measure ℝ).restrict IZ
  let W := dysonMorseRay G₁ d
  let C := dysonMorseRay G₁ (I*d)
  let Z := dysonMorseRay G₂ (I*e)
  let L := dysonMorseSignedSinglePoleProductKernel G₁ d fW fC
  let F := dysonLocalDescentTinyAnnulusExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e fW fZ fC
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hDirectionZ : dysonSaddleHessian x u₂ v₂*(I*e)^2=(κ:ℂ) := by
    calc
      _ = -(dysonSaddleHessian x u₂ v₂*e^2) := by rw [mul_pow,I_sq];ring
      _ = _ := by rw [hD₂,neg_neg]
  have hTiny : IC ⊆ J := by intro s hs;exact ⟨by linarith only [hs.1,hr],by linarith only [hs.2,hr]⟩
  have hIZ : MeasurableSet IZ := measurableSet_Icc.inter (measurableSet_le measurable_const measurable_abs)
  have hWC : ContinuousOn W J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hCC : ContinuousOn C J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hIdU hSmall₁
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZC : ContinuousOn Z J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hSmall₂
    id continuous_id (fun _ hp => abs_le.mpr hp)
  let EW := J.piecewise W (fun _ => (0:ℂ))
  let EC := J.piecewise C (fun _ => (0:ℂ))
  let EZ := J.piecewise Z (fun _ => (0:ℂ))
  have hEWM : Measurable EW := hWC.measurable_piecewise continuousOn_const measurableSet_Icc
  have hECM : Measurable EC := hCC.measurable_piecewise continuousOn_const measurableSet_Icc
  have hEZM : Measurable EZ := hZC.measurable_piecewise continuousOn_const measurableSet_Icc
  let F₀ := fun p : (ℝ×ℝ)×ℝ =>
    let w := dysonConjugateIf fW (EW p.1.1)
    let c := dysonConjugateIf fC (EC p.1.2)
    let z := dysonConjugateIf fZ (EZ p.2)
    dysonConjugateIf fW (deriv W p.1.1)*dysonConjugateIf fC (deriv C p.1.2)*dysonConjugateIf fZ (deriv Z p.2)*
      (Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/((w-c)*(w-z)*(c-z))
  have hF₀M : Measurable F₀ := by
    have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
    have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
    have hFirst : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1) := measurable_fst.fst
    have hSecond : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.2) := measurable_fst.snd
    have hThird : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2) := measurable_snd
    have hWPoint := (continuous_dysonConjugateIf fW).measurable.comp (hEWM.comp hFirst)
    have hWVel := (continuous_dysonConjugateIf fW).measurable.comp ((measurable_deriv W).comp hFirst)
    have hCPoint := (continuous_dysonConjugateIf fC).measurable.comp (hECM.comp hSecond)
    have hCVel := (continuous_dysonConjugateIf fC).measurable.comp ((measurable_deriv C).comp hSecond)
    have hZPoint := (continuous_dysonConjugateIf fZ).measurable.comp (hEZM.comp hThird)
    have hZVel := (continuous_dysonConjugateIf fZ).measurable.comp ((measurable_deriv Z).comp hThird)
    have hExp : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        Complex.exp ((((a-b)/t:ℝ):ℂ)*dysonConjugateIf fC (EC p.1.2))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul hCPoint)
    have hConst : Measurable (fun _ : (ℝ × ℝ) × ℝ => Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))) :=
      measurable_const
    exact (((hWVel.mul hCVel).mul hZVel).mul
      (((hConst.mul hExp).mul (hFa.comp hWPoint)).div (hFb.comp hZPoint))).div
        (((hWPoint.sub hCPoint).mul (hWPoint.sub hZPoint)).mul (hCPoint.sub hZPoint))
  have hMem : ∀ᵐ p ∂(μ.prod ν).prod ρ,p.1.1 ∈ J ∧ p.1.2 ∈ IC ∧ p.2 ∈ IZ := by
    dsimp only [μ,ν,ρ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact (ae_restrict_mem ((measurableSet_Icc.prod measurableSet_Icc).prod hIZ)).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  have hFEq : F =ᵐ[(μ.prod ν).prod ρ] F₀ := by
    filter_upwards [hMem] with p hp
    dsimp only [F,F₀,dysonLocalDescentTinyAnnulusExponentialKernel,EW,EC,EZ,W,C,Z,a,b]
    rw [Set.piecewise_eq_of_mem J _ _ hp.1,Set.piecewise_eq_of_mem J _ _ (hTiny hp.2.1),Set.piecewise_eq_of_mem J _ _ hp.2.2.1]
  have hFM : AEStronglyMeasurable F ((μ.prod ν).prod ρ) := hF₀M.aestronglyMeasurable.congr hFEq.symm
  have hLocal := dysonMorse_same_chart_tiny_ascent_singlePole_integrable_integral_norm_le x ht hv₁ hMass₁
    G₁ hG₁ hSrc₁ hTarget₁ hd hr hSmall₁ fW fC
  have hLI : Integrable L (μ.prod ν) := by simpa only [L,μ,ν,IC,J,IntegrableOn,Measure.prod_restrict] using hLocal.1
  have hLB : (∫ p,‖L p‖ ∂μ.prod ν) ≤ 1000000*r := by simpa only [L,μ,ν,IC,J,Measure.prod_restrict] using hLocal.2
  have hOneFull : IntegrableOn (fun _ : ℝ => (1:ℝ)) J volume := continuousOn_const.integrableOn_compact isCompact_Icc
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) ρ := hOneFull.mono_set inter_subset_left
  have hOneB : (∫ _ : ℝ,(1:ℝ) ∂ρ) ≤ 20*r := by
    have h := setIntegral_mono_set hOneFull (ae_of_all _ fun _ => (by norm_num : (0:ℝ) ≤ 1))
      (Filter.Eventually.of_forall (show ∀ x ∈ IZ, x ∈ J from inter_subset_left))
    have hMass : (∫ _ : ℝ,(1:ℝ) ∂μ)=20*r := by
      rw [integral_const]
      simp only [μ,J,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
        Real.volume_real_Icc_of_le (by linarith only [hr] : -(10*r) ≤ 10*r)]
      ring
    exact h.trans_eq hMass
  let M := fun p : (ℝ×ℝ)×ℝ => (900/r^2)*‖L p.1‖
  have hMI : Integrable M ((μ.prod ν).prod ρ) := by
    simpa only [M,mul_one] using (hLI.norm.mul_prod hOne).const_mul (900/r^2)
  have hDom : ∀ᵐ p ∂(μ.prod ν).prod ρ,‖F p‖ ≤ M p := by
    filter_upwards [hMem] with p hp
    have hpW := abs_le.mpr hp.1
    have hpC := abs_le.mpr (hTiny hp.2.1)
    have hpZ := abs_le.mpr hp.2.2.1
    have hWU := im_dysonMorseRay_pos x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁ hpW
    have hZPoint := dysonMorseRay_point_data x hv₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hSmall₂ hpZ
    have hZLower := (dyson_band_morse_source_point_commonCap_bounds x ht hv₂ hMass₂ rfl k₂
      (hBand₂.trans (by norm_num : (1/4:ℝ) ≤ 1/2)) hP1 hN hT hInv hb hZPoint.2.1).2
    have hZU : 0 < (Z p.2).im := (inv_pos.mpr (by positivity : 0 < 8*P)).trans_le hZLower
    have hWP := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁ hpW
    rw [hD₁] at hWP
    have hPhaseW : finiteDysonPhase t a x (W p.1.1)=dysonCriticalPhase x ht a-((κ*p.1.1^2/2:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      change finiteDysonPhase t a x (W p.1.1)-finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)= -(κ:ℂ)*(p.1.1:ℂ)^2/2 at hWP
      push_cast
      linear_combination hWP
    have hZP := dysonMorseRay_phase_eq x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hSmall₂ hpZ
    rw [hDirectionZ] at hZP
    have hPhaseZ : finiteDysonPhase t b x (Z p.2)=dysonCriticalPhase x ht b+((κ*p.2^2/2:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      change finiteDysonPhase t b x (Z p.2)-finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)=(κ:ℂ)*(p.2:ℂ)^2/2 at hZP
      push_cast
      linear_combination hZP
    have hQ : (P^2)⁻¹ ≤ κ*p.2^2/2 := by
      have hSq : r^2 ≤ p.2^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hr.le hp.2.2.2 2
      have h := mul_le_mul_of_nonneg_left hSq hκ.le
      nlinarith only [h,hScale]
    have hWPoint := dysonMorseRay_point_data x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁ hpW
    have hCPoint := dysonMorseRay_point_data x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hIdU hSmall₁ hpC
    have hWNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ rfl k₁
      (hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2)) hP1 hN hT hInv ha hWPoint.2.1).1
    have hCNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ rfl k₁
      (hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2)) hP1 hN hT hInv ha hCPoint.2.1).1
    have hP5 : P ≤ P^5 := by
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hP1 (n:=4)) hP0.le
      nlinarith only [h]
    let w := dysonConjugateIf fW (W p.1.1)
    let c := dysonConjugateIf fC (C p.1.2)
    let z := dysonConjugateIf fZ (Z p.2)
    let B := Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z
    have hHalf := norm_dyson_local_exponential_weight_le_half_gaussian x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
      hP1 hN hT hInv hA hAP hX ha hb hShift (by positivity : 0 ≤ κ*p.1.1^2/2) hQ hWU hZU hPhaseW hPhaseZ
      ((Complex.abs_re_le_norm _).trans (hWNorm.trans (by nlinarith only [hP5,hP0])))
      ((Complex.abs_re_le_norm _).trans hCNorm) fW fC fZ
    have hWeight : ‖B‖ ≤ 3 := hHalf.trans (by
      have hExp : Real.exp (-(κ*p.2^2/2)/2) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hNonneg : 0 ≤ κ*p.2^2/2 := by positivity
        linarith only [hNonneg]
      nlinarith only [hExp])
    obtain ⟨V,hDZ,hVB⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hSmall₂ hpZ
    have hVelZ : ‖dysonConjugateIf fZ (deriv Z p.2)‖ ≤ 3 := by rw [norm_dysonConjugateIf,hDZ.deriv];exact hVB
    have hGap := dysonMorse_local_tiny_annulus_pole_bounds x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂
      hTarget₁ hTarget₂ hd hNear he hr hSmall₁ hSmall₂ hCenters hp.2.2.2 hpZ
    have hGapW : r/10 ≤ ‖w-z‖ := hGap.1 p.1.1 hpW fW fZ
    have hGapC : r/10 ≤ ‖c-z‖ := hGap.2 p.1.2 (abs_le.mpr hp.2.1) fC fZ
    have hDen : (r/10)*(r/10) ≤ ‖w-z‖*‖c-z‖ := mul_le_mul hGapW hGapC (by positivity) (norm_nonneg _)
    have hNumer : ‖dysonConjugateIf fZ (deriv Z p.2)‖*‖B‖ ≤ 9 :=
      (mul_le_mul hVelZ hWeight (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)
    have hFraction : (‖dysonConjugateIf fZ (deriv Z p.2)‖*‖B‖)/(‖w-z‖*‖c-z‖) ≤ 900/r^2 := by
      apply (div_le_div_iff₀ (mul_pos ((by positivity : 0 < r/10).trans_le hGapW)
        ((by positivity : 0 < r/10).trans_le hGapC)) (sq_pos_of_pos hr)).mpr
      have hN := mul_le_mul_of_nonneg_right hNumer (sq_nonneg r)
      have hD := mul_le_mul_of_nonneg_left hDen (by norm_num : (0:ℝ) ≤ 900)
      nlinarith only [hN,hD]
    have hFactor : ‖F p‖=‖L p.1‖*((‖dysonConjugateIf fZ (deriv Z p.2)‖*‖B‖)/(‖w-z‖*‖c-z‖)) := by
      simp only [F,dysonLocalDescentTinyAnnulusExponentialKernel,L,dysonMorseSignedSinglePoleProductKernel,
        B,w,c,z,W,C,Z,a,b,norm_mul,norm_div]
      ring
    exact hFactor.le.trans (by simpa only [M,mul_comm] using mul_le_mul_of_nonneg_left hFraction (norm_nonneg (L p.1)))
  have hFI : Integrable F ((μ.prod ν).prod ρ) := hMI.mono' hFM hDom
  have hMB : (∫ p,M p ∂(μ.prod ν).prod ρ) ≤ (10^13:ℝ) := by
    have hProd := mul_le_mul hLB hOneB (integral_nonneg (fun _ => by norm_num : ∀ _ : ℝ,0 ≤ (1:ℝ))) (by positivity : 0 ≤ 1000000*r)
    have hFactor := integral_prod_mul (μ:=μ.prod ν) (ν:=ρ) (fun p => ‖L p‖) (fun _ : ℝ => (1:ℝ))
    simp only [mul_one] at hFactor
    dsimp only [M]
    rw [integral_const_mul,hFactor]
    have h := mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ 900/r^2)
    have hEq : (900/r^2)*((1000000*r)*(20*r))=18000000000 := by field_simp [hr.ne'];ring
    rw [hEq] at h
    exact h.trans (by norm_num)
  have hOut := And.intro hFI ((integral_mono_ae hFI.norm hMI hDom).trans hMB)
  simpa only [F,dysonLocalDescentTinyAnnulusMeasure,μ,ν,ρ,J,IC,IZ] using hOut

end
end AggarwalHuang
