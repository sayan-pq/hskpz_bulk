import AggarwalHuang.DysonMorseTinyAscentFarGaussianPoleMass
import AggarwalHuang.DysonMorseLocalDescentFarAscentGaussianMass
import AggarwalHuang.DysonMorseTinyAscentSinglePoleMass
import AggarwalHuang.DysonLocalExponentialGaussianWeight
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds
import AggarwalHuang.ThreePoleFarSectionIntegral

/-! # Actual local Ga × tiny own core × far-ascent exponential cross integral -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6500000

def dysonLocalTinyFarQEMeasure (κ r P : ℝ) : Measure ((ℝ×ℝ)×ℝ) :=
  (((volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))).prod
    (volume.restrict (Icc (-(r/30)) (r/30) ∩ {s | κ*s^2/2 ≤ (P^2)⁻¹/1000}))).prod
      (volume.restrict (Ioi (100*(P^2)⁻¹)))

def dysonLocalTinyFarExponentialKernel {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u₁ v₁ u₂ v₂ : ℝ) (G : OpenPartialHomeomorph ℂ ℂ) (d : ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (τ : ((ℝ×ℝ)×ℝ) → ℂ) (e f g : Bool) (p : (ℝ×ℝ)×ℝ) : ℂ :=
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let W := dysonMorseRay G d
  let C := dysonMorseRay G (I*d)
  let Z₀ := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
  let w := dysonConjugateIf e (W p.1.1)
  let c := dysonConjugateIf f (C p.1.2)
  let z := dysonConjugateIf g (Z₀ p.2)
  let V := (deriv (finiteDysonPhase t b x) (Z₀ p.2))⁻¹
  let weight := Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z
  τ p*(dysonConjugateIf e (deriv W p.1.1)*dysonConjugateIf f (deriv C p.1.2)*dysonConjugateIf g V*weight/
    ((w-c)*(w-z)*(c-z)))

theorem dyson_local_tiny_far_exponential_integrable_integral_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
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
    (Z : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ q,0 < (Z q).im)
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (τ : ((ℝ×ℝ)×ℝ) → ℂ)
    (hτ : AEStronglyMeasurable τ (dysonLocalTinyFarQEMeasure κ r P))
    (hτB : ∀ᵐ p ∂dysonLocalTinyFarQEMeasure κ r P,‖τ p‖ ≤ 1) (e f g : Bool) :
    Integrable (dysonLocalTinyFarExponentialKernel x t u₁ v₁ u₂ v₂ G d Z τ e f g)
      (dysonLocalTinyFarQEMeasure κ r P) ∧
    (∫ p,‖dysonLocalTinyFarExponentialKernel x t u₁ v₁ u₂ v₂ G d Z τ e f g p‖
      ∂dysonLocalTinyFarQEMeasure κ r P) ≤ 100000000000000000000000*(Real.log P)^3 := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let J := Icc (-(10*r)) (10*r)
  let IC := Icc (-(r/30)) (r/30) ∩ {s : ℝ | κ*s^2/2 ≤ (P^2)⁻¹/1000}
  let Q := 100*(P^2)⁻¹
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ).restrict IC
  let ρ := (volume : Measure ℝ).restrict (Ioi Q)
  let W := dysonMorseRay G d
  let C := dysonMorseRay G (I*d)
  let EW := J.piecewise W (fun _ => (0:ℂ))
  let EC := J.piecewise C (fun _ => (0:ℂ))
  let Z₀ := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
  let V := fun q => (deriv (finiteDysonPhase t b x) (Z₀ q))⁻¹
  let K := fun p : ℝ×ℝ => ‖dysonConjugateIf e (deriv W p.1)*dysonConjugateIf f (deriv C p.2)/
    (dysonConjugateIf e (EW p.1)-dysonConjugateIf f (EC p.2))‖
  let FA := fun p : ℝ×ℝ => Real.exp (-p.2/2)*‖V p.2‖/
    ‖dysonConjugateIf e (EW p.1)-dysonConjugateIf g (Z₀ p.2)‖^2
  let FC := fun p : ℝ×ℝ => Real.exp (-p.2/2)*‖V p.2‖/
    ‖dysonConjugateIf f (EC p.1)-dysonConjugateIf g (Z₀ p.2)‖^2
  let M := 2000000000000000*(Real.log P)^3/r
  let F := dysonLocalTinyFarExponentialKernel x t u₁ v₁ u₂ v₂ G d Z τ e f g
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hLog : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hM : 0 ≤ M := by dsimp only [M];positivity
  have hdL : (6/7:ℝ) ≤ ‖d‖ := by rw [hd];norm_num
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hId : ‖I*d‖=1 := by rw [norm_mul,norm_I,hd,one_mul]
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by rw [hId];norm_num
  have hDirectionC : dysonSaddleHessian x u₁ v₁*(I*d)^2=(κ:ℂ) := by
    calc
      _ = -(dysonSaddleHessian x u₁ v₁*d^2) := by rw [mul_pow,I_sq];ring
      _ = _ := by rw [hDirection,neg_neg]
  have hIC : MeasurableSet IC := measurableSet_Icc.inter
    (measurableSet_le (by fun_prop) measurable_const)
  have hTiny {s : ℝ} (hs : s ∈ IC) : s ∈ J := by
    exact ⟨by linarith only [hs.1.1,hr],by linarith only [hs.1.2,hr]⟩
  have hWC : ContinuousOn W J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G hG hSrc hTarget hdU hSmall
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hCC : ContinuousOn C J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G hG hSrc hTarget hIdU hSmall
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hEWM : Measurable EW := hWC.measurable_piecewise continuousOn_const measurableSet_Icc
  have hECM : Measurable EC := hCC.measurable_piecewise continuousOn_const measurableSet_Icc
  have hZM : Measurable Z₀ := measurable_positiveComplexCurveExtension Z _
  have hVM : Measurable V := ((measurable_deriv _).comp hZM).inv
  have hSign (i : Bool) : Measurable (dysonConjugateIf i) :=
    (continuous_dysonConjugateIf i).measurable
  have hFst : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hSnd : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hX₁ := (hSign e).comp (hEWM.comp hFst)
  have hX₂ := (hSign f).comp (hECM.comp hFst)
  have hY₂ := (hSign f).comp (hECM.comp hSnd)
  have hZ₂ := (hSign g).comp (hZM.comp hSnd)
  have hDX := (hSign e).comp ((measurable_deriv W).comp hFst)
  have hDY := (hSign f).comp ((measurable_deriv C).comp hSnd)
  have hKM : Measurable K := ((hDX.mul hDY).div (hX₁.sub hY₂)).norm
  have hWeight : Measurable (fun p : ℝ × ℝ => Real.exp (-p.2 / 2) * ‖V p.2‖) :=
    (Real.continuous_exp.measurable.comp (hSnd.neg.div_const 2)).mul (hVM.comp hSnd).norm
  have hAM : Measurable FA := hWeight.div ((hX₁.sub hZ₂).norm.pow_const 2)
  have hCM : Measurable FC := hWeight.div ((hX₂.sub hZ₂).norm.pow_const 2)
  have hZU₀ (q : ℝ) (hq : q ∈ Ioi Q) : 0 < (Z₀ q).im := by
    rw [show Z₀ q=Z ⟨q,hQ.trans hq⟩ from positiveCurveExtension_of_pos Z _ (hQ.trans hq)]
    exact hZU _
  have hZI : InjOn Z₀ (Ioi Q) := injOn_positiveCurveExtension_of_unit_phase
    (finiteDysonPhase t b x) Z (stieltjesSpectralPoint u₂ v₂)
    (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) hZP hQ.le
  have hKEqual : K =ᵐ[μ.prod ν] (fun p => ‖dysonMorseSignedSinglePoleProductKernel G d e f p‖) := by
    rw [show μ.prod ν=(volume.prod volume).restrict (J ×ˢ IC) by dsimp only [μ,ν];rw [Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod hIC)] with p hp
    dsimp only [K,dysonMorseSignedSinglePoleProductKernel,EW,EC]
    rw [Set.piecewise_eq_of_mem J _ _ hp.1,Set.piecewise_eq_of_mem J _ _ (hTiny hp.2)]
  have hLocal := dysonMorse_same_chart_tiny_ascent_singlePole_integrable_integral_norm_le x ht hv₁ hMass₁
    G hG hSrc hTarget hd hr hSmall e f
  have hSub : J ×ˢ IC ⊆ J ×ˢ Icc (-(r/30)) (r/30) := Set.prod_mono Subset.rfl inter_subset_left
  have hLocalI : Integrable K (μ.prod ν) := by
    have hFullI : IntegrableOn (fun p => ‖dysonMorseSignedSinglePoleProductKernel G d e f p‖)
        (J ×ˢ Icc (-(r/30)) (r/30)) (volume.prod volume) := hLocal.1.norm
    have h := hFullI.mono_set hSub
    rw [IntegrableOn,←Measure.prod_restrict] at h
    exact h.congr hKEqual.symm
  have hLocalB : (∫ p,K p ∂μ.prod ν) ≤ 1000000*r := by
    rw [integral_congr_ae hKEqual,Measure.prod_restrict]
    exact (setIntegral_mono_set hLocal.1.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)).trans hLocal.2
  have hAI : ∀ᵐ p ∂μ,Integrable (fun q => FA (p,q)) ρ ∧ (∫ q,FA (p,q) ∂ρ) ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    have hpAbs : |p| ≤ 10*r := abs_le.mpr hp
    have hOrd := dysonMorse_local_descent_far_ascent_gaussian_mass x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ (by linarith only [hP]) hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget
      d hdL hdU hr hpAbs hSmall hκ hDirection hScale Z hZU hZP
    have hWU := im_dysonMorseRay_pos x hv₁ G hG hSrc hTarget hdU hSmall hpAbs
    have hRef := farGaussianPoleSection_reflected_integrable_integral_le (W p) Z₀ V hWU.le hZM hVM
      (fun q hq => (hZU₀ q hq).le) hZI hOrd.1 hOrd.2 e g
    dsimp only [FA]
    rw [show EW p=W p from Set.piecewise_eq_of_mem J _ _ hp]
    refine ⟨hRef.1,hRef.2.trans ?_⟩
    dsimp only [M]
    exact div_le_div_of_nonneg_right (by nlinarith only [pow_nonneg hLog 3]) hr.le
  have hCI : ∀ᵐ s ∂ν,Integrable (fun q => FC (s,q)) ρ ∧ (∫ q,FC (s,q) ∂ρ) ≤ M := by
    filter_upwards [ae_restrict_mem hIC] with s hs
    have hsAbs : |s| ≤ r/30 := abs_le.mpr hs.1
    have hOrd := dysonMorse_tiny_ascent_far_ascent_gaussian_mass x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget
      (I*d) hId hr hsAbs hSmall hκ hDirectionC hScale hs.2 Z hZU hZP
    have hCU := im_dysonMorseRay_pos x hv₁ G hG hSrc hTarget hIdU hSmall (abs_le.mpr (hTiny hs))
    have hRef := farGaussianPoleSection_reflected_integrable_integral_le (C s) Z₀ V hCU.le hZM hVM
      (fun q hq => (hZU₀ q hq).le) hZI hOrd.1 hOrd.2 f g
    simpa only [FC,show EC s=C s from Set.piecewise_eq_of_mem J _ _ (hTiny hs),M,ρ] using! hRef
  let B₀ := fun p : (ℝ×ℝ)×ℝ =>
    let w := dysonConjugateIf e (EW p.1.1)
    let c := dysonConjugateIf f (EC p.1.2)
    let z := dysonConjugateIf g (Z₀ p.2)
    dysonConjugateIf e (deriv W p.1.1)*dysonConjugateIf f (deriv C p.1.2)*dysonConjugateIf g (V p.2)*
      (Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/((w-c)*(w-z)*(c-z))
  have hBM : Measurable B₀ := by
    have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
    have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
    have hFirst : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1) := measurable_fst.fst
    have hSecond : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.2) := measurable_fst.snd
    have hThird : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2) := measurable_snd
    have hWPoint := (continuous_dysonConjugateIf e).measurable.comp (hEWM.comp hFirst)
    have hWVel := (continuous_dysonConjugateIf e).measurable.comp ((measurable_deriv W).comp hFirst)
    have hCPoint := (continuous_dysonConjugateIf f).measurable.comp (hECM.comp hSecond)
    have hCVel := (continuous_dysonConjugateIf f).measurable.comp ((measurable_deriv C).comp hSecond)
    have hZPoint := (continuous_dysonConjugateIf g).measurable.comp (hZM.comp hThird)
    have hZVel := (continuous_dysonConjugateIf g).measurable.comp (hVM.comp hThird)
    have hExp : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        Complex.exp ((((a-b)/t:ℝ):ℂ)*dysonConjugateIf f (EC p.1.2))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul hCPoint)
    have hConst : Measurable (fun _ : (ℝ × ℝ) × ℝ => Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))) :=
      measurable_const
    exact (((hWVel.mul hCVel).mul hZVel).mul
      (((hConst.mul hExp).mul (hFa.comp hWPoint)).div (hFb.comp hZPoint))).div
        (((hWPoint.sub hCPoint).mul (hWPoint.sub hZPoint)).mul (hCPoint.sub hZPoint))
  have hMem : ∀ᵐ p ∂(μ.prod ν).prod ρ,p.1.1 ∈ J ∧ p.1.2 ∈ IC ∧ p.2 ∈ Ioi Q := by
    dsimp only [μ,ν,ρ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact (ae_restrict_mem ((measurableSet_Icc.prod hIC).prod measurableSet_Ioi)).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  have hFEq : F =ᵐ[(μ.prod ν).prod ρ] (fun p => τ p*B₀ p) := by
    filter_upwards [hMem] with p hp
    dsimp only [F,dysonLocalTinyFarExponentialKernel,B₀,a,b,EW,EC,W,C,V,Z₀]
    rw [Set.piecewise_eq_of_mem J _ _ hp.1,Set.piecewise_eq_of_mem J _ _ (hTiny hp.2.1)]
  have hFM : AEStronglyMeasurable F ((μ.prod ν).prod ρ) :=
    (hτ.mul hBM.aestronglyMeasurable).congr hFEq.symm
  have hDom : ∀ᵐ p ∂(μ.prod ν).prod ρ,‖F p‖ ≤ ((3/2:ℝ)*K p.1)*(FA (p.1.1,p.2)+FC (p.1.2,p.2)) := by
    filter_upwards [hMem,hτB] with p hp hτp
    have hpW := abs_le.mpr hp.1
    have hpC := abs_le.mpr (hTiny hp.2.1)
    have hWU := im_dysonMorseRay_pos x hv₁ G hG hSrc hTarget hdU hSmall hpW
    have hCU := im_dysonMorseRay_pos x hv₁ G hG hSrc hTarget hIdU hSmall hpC
    have hWP := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G hG hSrc hTarget hdU hSmall hpW
    rw [hDirection] at hWP
    have hPhaseW : finiteDysonPhase t a x (W p.1.1)=dysonCriticalPhase x ht a-((κ*p.1.1^2/2:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      change finiteDysonPhase t a x (W p.1.1)-
        finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)= -(κ:ℂ)*(p.1.1:ℂ)^2/2 at hWP
      push_cast
      linear_combination hWP
    have hPhaseZ : finiteDysonPhase t b x (Z₀ p.2)=dysonCriticalPhase x ht b+(p.2:ℂ) := by
      dsimp only [Z₀]
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl,positiveCurveExtension_of_pos Z _ (hQ.trans hp.2.2)]
      exact hZP _
    have hWPoint := dysonMorseRay_point_data x hv₁ G hG hSrc hTarget hdU hSmall hpW
    have hCPoint := dysonMorseRay_point_data x hv₁ G hG hSrc hTarget hIdU hSmall hpC
    have hWNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ rfl k₁ hBand₁ hP1 hN hT hInv ha hWPoint.2.1).1
    have hCNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ rfl k₁ hBand₁ hP1 hN hT hInv ha hCPoint.2.1).1
    have hP5 : P ≤ P^5 := by
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hP1 (n:=4)) hP0.le
      nlinarith only [h]
    have hWeight := norm_dyson_local_exponential_weight_le_half_gaussian x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
      hP1 hN hT hInv hA hAP hX ha hb hShift (by positivity : 0 ≤ κ*p.1.1^2/2)
      (by have hFarVal : 100*(P^2)⁻¹ < p.2 := hp.2.2
          have hε : 0 < (P^2)⁻¹ := by positivity
          linarith only [hFarVal,hε]) hWU (hZU₀ _ hp.2.2) hPhaseW hPhaseZ
      ((Complex.abs_re_le_norm _).trans (hWNorm.trans (by nlinarith only [hP5,hP0])))
      ((Complex.abs_re_le_norm _).trans hCNorm) e f g
    have hPoint := norm_three_pole_le_local_cauchy_far_sections
      (w:=dysonConjugateIf e (W p.1.1)) (c:=dysonConjugateIf f (C p.1.2)) (z:=dysonConjugateIf g (Z₀ p.2))
      (dw:=dysonConjugateIf e (deriv W p.1.1))
      (dc:=dysonConjugateIf f (deriv C p.1.2)) (dz:=dysonConjugateIf g (V p.2)) hWeight
    have hNormF : ‖F p‖ ≤ ‖B₀ p‖ := by
      have hEq : F p=τ p*B₀ p := by
        dsimp only [F,dysonLocalTinyFarExponentialKernel,B₀,a,b,EW,EC,W,C,V,Z₀]
        rw [Set.piecewise_eq_of_mem J _ _ hp.1,Set.piecewise_eq_of_mem J _ _ (hTiny hp.2.1)]
      rw [hEq,norm_mul]
      exact (mul_le_mul_of_nonneg_right hτp (norm_nonneg _)).trans_eq (one_mul _)
    have hEqEW : EW p.1.1=W p.1.1 := Set.piecewise_eq_of_mem J _ _ hp.1
    have hEqEC : EC p.1.2=C p.1.2 := Set.piecewise_eq_of_mem J _ _ (hTiny hp.2.1)
    apply hNormF.trans
    simpa only [B₀,hEqEW,hEqEC,K,FA,FC,norm_dysonConjugateIf] using hPoint
  have hTriple := three_pole_far_sections_integrable_integral_norm_le μ ν ρ (fun p => (3/2:ℝ)*K p) FA FC hM
    (measurable_const.mul hKM) hAM hCM (fun p => by positivity)
    (fun p => by dsimp only [FA];positivity) (fun p => by dsimp only [FC];positivity)
    (hLocalI.const_mul _) (show (∫ p,(3/2:ℝ)*K p ∂μ.prod ν) ≤ (3/2:ℝ)*(1000000*r) by
      rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hLocalB (by norm_num)) hAI hCI F hFM hDom
  refine ⟨hTriple.1,hTriple.2.trans ?_⟩
  dsimp only [M]
  have hCancel : 2*(2000000000000000*(Real.log P)^3/r)*((3/2:ℝ)*(1000000*r))=
      6000000000000000000000*(Real.log P)^3 := by field_simp [hr.ne'];ring
  rw [hCancel]
  nlinarith only [pow_nonneg hLog 3]

end
end AggarwalHuang
