import AggarwalHuang.DysonExponentialDescendingGaussianWeight
import AggarwalHuang.DysonExponentialCoreAnnulusPoleMass
import AggarwalHuang.ThreePoleFarSectionIntegral

/-! # The true far-descent, tiny-core, intermediate-ascent exponential integral -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6500000

def dysonTinyAnnulusFarDescentMeasure (r P : ℝ) : Measure ((ℝ×ℝ)×ℝ) :=
  (((volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))).prod
    (volume.restrict (Icc (-(10*r)) (10*r) ∩ {p : ℝ | r ≤ |p|}))).prod
      (volume.restrict (Ioi (100*(P^2)⁻¹)))

def dysonTinyAnnulusFarDescentExponentialKernel {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u₁ v₁ u₂ v₂ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (W : C(Ioi (0:ℝ),ℂ)) (fW fZ fC : Bool) (p : (ℝ×ℝ)×ℝ) : ℂ :=
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let C := dysonMorseRay G₁ (I*d)
  let Z := dysonMorseRay G₂ (I*e)
  let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁)
  let w := dysonConjugateIf fW (W₀ p.2)
  let c := dysonConjugateIf fC (C p.1.1)
  let z := dysonConjugateIf fZ (Z p.1.2)
  let dw := dysonConjugateIf fW ((deriv (finiteDysonPhase t a x) (W₀ p.2))⁻¹)
  let dc := dysonConjugateIf fC (deriv C p.1.1)
  let dz := dysonConjugateIf fZ (deriv Z p.1.2)
  dc*dz*dw*(Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*
    Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/
          ((w-c)*(w-z)*(c-z))

theorem DysonDescentGraphPhaseData.morse_far_descent_annulus_exponential_integrable_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} (hv₂ : 0 < v₂)
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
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
    (l fW fZ fC : Bool) :
    Integrable (dysonTinyAnnulusFarDescentExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e
      (D.sheet l) fW fZ fC) (dysonTinyAnnulusFarDescentMeasure r P) ∧
      (∫ p,‖dysonTinyAnnulusFarDescentExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e
        (D.sheet l) fW fZ fC p‖ ∂dysonTinyAnnulusFarDescentMeasure r P) ≤
          (10^18:ℝ)*(Real.log P)^3 := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let J := Icc (-(10*r)) (10*r)
  let IC := Icc (-(r/30)) (r/30)
  let IZ := J ∩ {p : ℝ | r ≤ |p|}
  let Q := 100*(P^2)⁻¹
  let μ := (volume : Measure ℝ).restrict IC
  let ν := (volume : Measure ℝ).restrict IZ
  let ρ := (volume : Measure ℝ).restrict (Ioi Q)
  let C := dysonMorseRay G₁ (I*d)
  let Z := dysonMorseRay G₂ (I*e)
  let EC := J.piecewise C (fun _ => (0:ℂ))
  let EZ := J.piecewise Z (fun _ => (0:ℂ))
  let W := D.sheet l
  let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁)
  let V := fun q => (deriv (finiteDysonPhase t a x) (W₀ q))⁻¹
  let K := fun p : ℝ×ℝ => ‖dysonConjugateIf fC (deriv C p.1)*dysonConjugateIf fZ (deriv Z p.2)/
    (dysonConjugateIf fC (EC p.1)-dysonConjugateIf fZ (EZ p.2))‖
  let AC := fun p : ℝ×ℝ => Real.exp (-p.2/2)*‖V p.2‖/
    ‖dysonConjugateIf fC (EC p.1)-dysonConjugateIf fW (W₀ p.2)‖^2
  let AZ := fun p : ℝ×ℝ => Real.exp (-p.2/2)*‖V p.2‖/
    ‖dysonConjugateIf fZ (EZ p.1)-dysonConjugateIf fW (W₀ p.2)‖^2
  let M := 20000000000000*(Real.log P)^3/r
  let F := dysonTinyAnnulusFarDescentExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e W fW fZ fC
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hLog : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hM : 0 ≤ M := by dsimp only [M];positivity
  have hBandHalf₁ := hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hBandHalf₂ := hBand₂.trans (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hdU : ‖I*d‖ ≤ (8/7:ℝ) := by simp only [norm_mul,norm_I,hd];norm_num
  have hdL : (6/7:ℝ) ≤ ‖I*d‖ := by simp only [norm_mul,norm_I,hd];norm_num
  have heU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have heL : (6/7:ℝ) ≤ ‖I*e‖ := by
    have h' := norm_sub_norm_le d e
    rw [hd,norm_sub_rev] at h'
    simp only [norm_mul,norm_I,one_mul]
    linarith only [hNear,h']
  have hDirectionC : dysonSaddleHessian x u₁ v₁*(I*d)^2=(κ:ℂ) := by
    calc
      _ = -(dysonSaddleHessian x u₁ v₁*d^2) := by rw [mul_pow,I_sq];ring
      _ = _ := by rw [hD₁,neg_neg]
  have hDirectionZ : dysonSaddleHessian x u₂ v₂*(I*e)^2=(κ:ℂ) := by
    calc
      _ = -(dysonSaddleHessian x u₂ v₂*e^2) := by rw [mul_pow,I_sq];ring
      _ = _ := by rw [hD₂,neg_neg]
  have hIZ : MeasurableSet IZ := measurableSet_Icc.inter (measurableSet_le measurable_const (by fun_prop))
  have hCoreSub : IC ⊆ J := fun s hs => ⟨by linarith only [hs.1,hr],by linarith only [hs.2,hr]⟩
  have hCC : ContinuousOn C J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁
    id continuous_id (fun _ hs => abs_le.mpr hs)
  have hZC : ContinuousOn Z J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ heU hSmall₂
    id continuous_id (fun _ hs => abs_le.mpr hs)
  have hECM : Measurable EC := hCC.measurable_piecewise continuousOn_const measurableSet_Icc
  have hEZM : Measurable EZ := hZC.measurable_piecewise continuousOn_const measurableSet_Icc
  have hWM : Measurable W₀ := measurable_positiveComplexCurveExtension W _
  have hVM : Measurable V := ((measurable_deriv _).comp hWM).inv
  have hSign (i : Bool) : Measurable (dysonConjugateIf i) :=
    (continuous_dysonConjugateIf i).measurable
  have hFst : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hSnd : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hX₁ := (hSign fC).comp (hECM.comp hFst)
  have hX₂ := (hSign fZ).comp (hEZM.comp hFst)
  have hY₂ := (hSign fZ).comp (hEZM.comp hSnd)
  have hZ₂ := (hSign fW).comp (hWM.comp hSnd)
  have hDX := (hSign fC).comp ((measurable_deriv C).comp hFst)
  have hDY := (hSign fZ).comp ((measurable_deriv Z).comp hSnd)
  have hKM : Measurable K := ((hDX.mul hDY).div (hX₁.sub hY₂)).norm
  have hWeight : Measurable (fun p : ℝ × ℝ => Real.exp (-p.2 / 2) * ‖V p.2‖) :=
    (Real.continuous_exp.measurable.comp (hSnd.neg.div_const 2)).mul (hVM.comp hSnd).norm
  have hAM : Measurable AC := hWeight.div ((hX₁.sub hZ₂).norm.pow_const 2)
  have hZM : Measurable AZ := hWeight.div ((hX₂.sub hZ₂).norm.pow_const 2)
  have hWU (q : ℝ) (hq : q ∈ Ioi Q) : 0 < (W₀ q).im := by
    rw [show W₀ q=W ⟨q,hQ.trans hq⟩ from positiveCurveExtension_of_pos W _ (hQ.trans hq)]
    exact D.sheet_upper l _
  have hWI : InjOn W₀ (Ioi Q) := by
    apply injOn_positiveCurveExtension_of_unit_phase (fun z => -finiteDysonPhase t a x z)
      W (stieltjesSpectralPoint u₁ v₁) (-finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)) _ hQ.le
    intro q
    dsimp only [W,a]
    rw [D.sheet_phase]
    ring
  have hCoreOrd (s : ℝ) (hs : s ∈ IC) :=
    dysonMorse_local_ascent_far_descent_gaussian_mass x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁
      hBandHalf₁ hBand₁ (by linarith only [hP]) hN hT hInv hA hAP hX ha ha
      (by rw [sub_self,abs_zero];positivity)
      G₁ hG₁ hSrc₁ hTarget₁ (I*d) hdL hdU hr
      (show |s| ≤ 10*r from abs_le.mpr (hCoreSub hs)) hSmall₁ hκ hDirectionC hScale
      W (D.sheet_upper l) (D.sheet_phase l) (D.sheet_endpoint l)
  have hZOrd (p : ℝ) (hp : p ∈ IZ) :=
    dysonMorse_local_ascent_far_descent_gaussian_mass x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁
      hBandHalf₂ hBand₁ (by linarith only [hP]) hN hT hInv hA hAP hX hb ha
      (by simpa only [abs_sub_comm] using hShift) G₂ hG₂ hSrc₂ hTarget₂ (I*e) heL heU hr
      (abs_le.mpr hp.1) hSmall₂ hκ hDirectionZ hScale W (D.sheet_upper l) (D.sheet_phase l) (D.sheet_endpoint l)
  have hAI : ∀ᵐ s ∂μ,Integrable (fun q => AC (s,q)) ρ ∧ (∫ q,AC (s,q) ∂ρ) ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hCU := im_dysonMorseRay_pos x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁ (abs_le.mpr (hCoreSub hs))
    have h := farGaussianPoleSection_reflected_integrable_integral_le (C s) W₀ V hCU.le hWM hVM
      (fun q hq => (hWU q hq).le) hWI (hCoreOrd s hs).1 (hCoreOrd s hs).2 fC fW
    simpa only [AC,M,ρ,show EC s=C s from Set.piecewise_eq_of_mem J _ _ (hCoreSub hs)] using! h
  have hZI : ∀ᵐ p ∂ν,Integrable (fun q => AZ (p,q)) ρ ∧ (∫ q,AZ (p,q) ∂ρ) ≤ M := by
    filter_upwards [ae_restrict_mem hIZ] with p hp
    have hZU := im_dysonMorseRay_pos x hv₂ G₂ hG₂ hSrc₂ hTarget₂ heU hSmall₂ (abs_le.mpr hp.1)
    have h := farGaussianPoleSection_reflected_integrable_integral_le (Z p) W₀ V hZU.le hWM hVM
      (fun q hq => (hWU q hq).le) hWI (hZOrd p hp).1 (hZOrd p hp).2 fZ fW
    simpa only [AZ,M,ρ,show EZ p=Z p from Set.piecewise_eq_of_mem J _ _ hp.1] using! h
  have hLocal := dysonMorse_tiny_core_annulus_cauchy_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hr hSmall₁ hSmall₂ hCenters fC fZ
  have hKEqual : K =ᵐ[μ.prod ν] (fun p => ‖dysonMorseTinyAnnulusSinglePoleKernel G₁ G₂ d e fC fZ p‖) := by
    rw [show μ.prod ν=(volume.prod volume).restrict (IC ×ˢ IZ) by dsimp only [μ,ν];rw [Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod hIZ)] with p hp
    dsimp only [K,dysonMorseTinyAnnulusSinglePoleKernel,EC,EZ,C,Z]
    rw [Set.piecewise_eq_of_mem J _ _ (hCoreSub hp.1),Set.piecewise_eq_of_mem J _ _ hp.2.1]
  have hKI : Integrable K (μ.prod ν) := by
    have hI : Integrable (fun p => ‖dysonMorseTinyAnnulusSinglePoleKernel G₁ G₂ d e fC fZ p‖) (μ.prod ν) := by
      exact hLocal.1.norm
    exact hI.congr hKEqual.symm
  have hKB : (∫ p,K p ∂μ.prod ν) ≤ 1000*r := by
    rw [integral_congr_ae hKEqual]
    exact hLocal.2
  let B₀ := fun p : (ℝ×ℝ)×ℝ =>
    let w := dysonConjugateIf fW (W₀ p.2)
    let c := dysonConjugateIf fC (EC p.1.1)
    let z := dysonConjugateIf fZ (EZ p.1.2)
    dysonConjugateIf fC (deriv C p.1.1)*dysonConjugateIf fZ (deriv Z p.1.2)*dysonConjugateIf fW (V p.2)*
      (Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/((w-c)*(w-z)*(c-z))
  have hBM : Measurable B₀ := by
    have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
    have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
    have hFirst : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1) := measurable_fst.fst
    have hSecond : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.2) := measurable_fst.snd
    have hThird : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2) := measurable_snd
    have hWPoint := (continuous_dysonConjugateIf fW).measurable.comp (hWM.comp hThird)
    have hWVel := (continuous_dysonConjugateIf fW).measurable.comp (hVM.comp hThird)
    have hCPoint := (continuous_dysonConjugateIf fC).measurable.comp (hECM.comp hFirst)
    have hCVel := (continuous_dysonConjugateIf fC).measurable.comp ((measurable_deriv C).comp hFirst)
    have hZPoint := (continuous_dysonConjugateIf fZ).measurable.comp (hEZM.comp hSecond)
    have hZVel := (continuous_dysonConjugateIf fZ).measurable.comp ((measurable_deriv Z).comp hSecond)
    have hExp : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        Complex.exp ((((a-b)/t:ℝ):ℂ)*dysonConjugateIf fC (EC p.1.1))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul hCPoint)
    have hConst : Measurable (fun _ : (ℝ × ℝ) × ℝ => Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))) :=
      measurable_const
    exact (((hCVel.mul hZVel).mul hWVel).mul
      (((hConst.mul hExp).mul (hFa.comp hWPoint)).div (hFb.comp hZPoint))).div
        (((hWPoint.sub hCPoint).mul (hWPoint.sub hZPoint)).mul (hCPoint.sub hZPoint))
  have hMem : ∀ᵐ p ∂(μ.prod ν).prod ρ,p.1.1 ∈ IC ∧ p.1.2 ∈ IZ ∧ p.2 ∈ Ioi Q := by
    dsimp only [μ,ν,ρ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact (ae_restrict_mem ((measurableSet_Icc.prod hIZ).prod measurableSet_Ioi)).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  have hFEq : F =ᵐ[(μ.prod ν).prod ρ] B₀ := by
    filter_upwards [hMem] with p hp
    dsimp only [F,dysonTinyAnnulusFarDescentExponentialKernel,B₀,a,b,EC,EZ,C,Z,V,W₀]
    rw [Set.piecewise_eq_of_mem J _ _ (hCoreSub hp.1),Set.piecewise_eq_of_mem J _ _ hp.2.1.1]
  have hFM : AEStronglyMeasurable F ((μ.prod ν).prod ρ) := hBM.aestronglyMeasurable.congr hFEq.symm
  have hDom : ∀ᵐ p ∂(μ.prod ν).prod ρ,‖F p‖ ≤ ((3/2:ℝ)*K p.1)*(AC (p.1.1,p.2)+AZ (p.1.2,p.2)) := by
    filter_upwards [hMem] with p hp
    have hpC := abs_le.mpr (hCoreSub hp.1)
    have hpZ := abs_le.mpr hp.2.1.1
    have hZU := im_dysonMorseRay_pos x hv₂ G₂ hG₂ hSrc₂ hTarget₂ heU hSmall₂ hpZ
    have hZP := dysonMorseRay_phase_eq x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ heU hSmall₂ hpZ
    rw [hDirectionZ] at hZP
    have hZP' : finiteDysonPhase t b x (Z p.1.2)=
        finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+((κ*p.1.2^2/2:ℝ):ℂ) := by
      change finiteDysonPhase t b x (Z p.1.2)-finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)=
        (κ:ℂ)*(p.1.2:ℂ)^2/2 at hZP
      push_cast
      linear_combination hZP
    have hCPoint := dysonMorseRay_point_data x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁ hpC
    have hq : 0 < p.2 := hQ.trans hp.2.2
    have hqCut : (P^2)⁻¹ ≤ p.2 := by
      have hε : 0 < (P^2)⁻¹ := by have hP0 : 0 < P := zero_lt_one.trans_le hP1;positivity
      have hFar : 100*(P^2)⁻¹ < p.2 := hp.2.2
      linarith only [hFar,hε]
    have hWeight := D.exponential_descending_gaussian_weight_bound hv₂ hMass₂ k₁ hBand₁
      hP1 hN hT hInv hA hAP hX ha hb hShift l ⟨p.2,hq⟩ hqCut (by positivity : 0 ≤ κ*p.1.2^2/2)
      hCPoint.2.1 hZU hZP' fW fZ fC
    have hWVal : W₀ p.2=D.sheet l ⟨p.2,hq⟩ := positiveCurveExtension_of_pos W _ hq
    have hPoint := norm_three_pole_le_local_cauchy_far_sections
      (w:=dysonConjugateIf fC (C p.1.1)) (c:=dysonConjugateIf fZ (Z p.1.2))
      (z:=dysonConjugateIf fW (W₀ p.2))
      (dw:=dysonConjugateIf fC (deriv C p.1.1)) (dc:=dysonConjugateIf fZ (deriv Z p.1.2))
      (dz:=dysonConjugateIf fW (V p.2)) (by simpa only [hWVal] using hWeight)
    have hEqEC : EC p.1.1=C p.1.1 := Set.piecewise_eq_of_mem J _ _ (hCoreSub hp.1)
    have hEqEZ : EZ p.1.2=Z p.1.2 := Set.piecewise_eq_of_mem J _ _ hp.2.1.1
    have hRaw : F p=B₀ p := by
      dsimp only [F,dysonTinyAnnulusFarDescentExponentialKernel,B₀,a,b,EC,EZ,C,Z,V,W₀]
      rw [Set.piecewise_eq_of_mem J _ _ (hCoreSub hp.1),Set.piecewise_eq_of_mem J _ _ hp.2.1.1]
    rw [hRaw]
    rw [←hWVal] at hPoint
    convert hPoint using 1
    all_goals simp only [B₀,hEqEC,hEqEZ,K,AC,AZ,norm_mul,norm_div,norm_sub_rev,norm_dysonConjugateIf]
    all_goals dsimp only [a,b,C,Z]
    all_goals ring
  have hTriple := three_pole_far_sections_integrable_integral_norm_le μ ν ρ (fun p => (3/2:ℝ)*K p) AC AZ hM
    (measurable_const.mul hKM) hAM hZM (fun p => by positivity)
    (fun p => by dsimp only [AC];positivity) (fun p => by dsimp only [AZ];positivity)
    (hKI.const_mul _) (show (∫ p,(3/2:ℝ)*K p ∂μ.prod ν) ≤ (3/2:ℝ)*(1000*r) by
      rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hKB (by norm_num)) hAI hZI F hFM hDom
  refine ⟨hTriple.1,hTriple.2.trans ?_⟩
  dsimp only [M]
  have hCancel : 2*(20000000000000*(Real.log P)^3/r)*((3/2:ℝ)*(1000*r))=
      60000000000000000*(Real.log P)^3 := by field_simp [hr.ne'];ring
  rw [hCancel]
  nlinarith only [pow_nonneg hLog 3]

end
end AggarwalHuang
