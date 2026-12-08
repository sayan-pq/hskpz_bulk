import AggarwalHuang.DysonNativeExponentialAnnulusPhaseIntegral
import AggarwalHuang.DysonForeignRadialCutSupport
import AggarwalHuang.FourPhaseCellAggregation

/-! # Source bounds for the actual phase/native exponential annulus -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 6500000

private theorem assoc_three_integrable_norm_le (J C Z : Set ℝ) (F : ((ℝ×ℝ)×ℝ) → ℂ) (B : ℝ)
    (hI : Integrable F ((((volume : Measure ℝ).restrict J).prod (volume.restrict C)).prod (volume.restrict Z)))
    (hB : (∫ p,‖F p‖ ∂((((volume : Measure ℝ).restrict J).prod (volume.restrict C)).prod (volume.restrict Z))) ≤ B) :
    IntegrableOn (fun p : ThreeParameterPoint => F ((p.1,p.2.1),p.2.2)) (J ×ˢ (C ×ˢ Z)) threeParameterVolume ∧
      (∫ p in J ×ˢ (C ×ˢ Z),‖F ((p.1,p.2.1),p.2.2)‖ ∂threeParameterVolume) ≤ B := by
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ).restrict C
  let ρ := (volume : Measure ℝ).restrict Z
  have hMP := (measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc
  constructor
  · simpa only [IntegrableOn,threeParameterVolume,μ,ν,ρ,Measure.prod_restrict] using!
      hMP.integrable_comp_of_integrable hI
  · change (∫ p,‖F ((p.1,p.2.1),p.2.2)‖ ∂threeParameterVolume.restrict (J ×ˢ (C ×ˢ Z))) ≤ B
    rw [threeParameterVolume,←Measure.prod_restrict,←Measure.prod_restrict]
    exact (hMP.integral_comp' (fun p => ‖F p‖)).le.trans hB

private theorem rotate_three_integrable_norm_le (C Z J : Set ℝ) (F : ((ℝ×ℝ)×ℝ) → ℂ) (B : ℝ)
    (hI : Integrable F ((((volume : Measure ℝ).restrict C).prod (volume.restrict Z)).prod (volume.restrict J)))
    (hB : (∫ p,‖F p‖ ∂((((volume : Measure ℝ).restrict C).prod (volume.restrict Z)).prod (volume.restrict J))) ≤ B) :
    IntegrableOn (fun p : ThreeParameterPoint => F ((p.2.1,p.2.2),p.1)) (J ×ˢ (C ×ˢ Z)) threeParameterVolume ∧
      (∫ p in J ×ˢ (C ×ˢ Z),‖F ((p.2.1,p.2.2),p.1)‖ ∂threeParameterVolume) ≤ B := by
  let μ := (volume : Measure ℝ).restrict J
  let ν := ((volume : Measure ℝ).restrict C).prod (volume.restrict Z)
  have hMP : MeasurePreserving (MeasurableEquiv.prodComm : ThreeParameterPoint ≃ᵐ ((ℝ×ℝ)×ℝ))
      (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
  constructor
  · simpa only [IntegrableOn,threeParameterVolume,μ,ν,Measure.prod_restrict] using!
      hMP.integrable_comp_of_integrable hI
  · change (∫ p,‖F ((p.2.1,p.2.2),p.1)‖ ∂threeParameterVolume.restrict (J ×ˢ (C ×ˢ Z))) ≤ B
    rw [threeParameterVolume,←Measure.prod_restrict,←Measure.prod_restrict]
    exact (hMP.integral_comp' (fun p => ‖F p‖)).le.trans hB

theorem DysonDescentGraphPhaseData.morse_native_annulus_cut_phase_arm_integrable_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : closedBall 0 (v₁/1600) ⊆ G₁.target) (hTarget₂ : closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hr : 0 < r) (hκ : 0 < κ)
    (hD₁ : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ)) (hD₂ : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r/100)
    (Sa Sb : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDiffB : Differentiable ℝ Sb)
    (hUA : ∀ s,0 < (Sa s).im) (hUB : ∀ s,0 < (Sb s).im)
    (hPA : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hPB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ))
    (l fW fZ fC isLocal coreArm foreignArm : Bool) :
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let Q := 100*(P^2)⁻¹
    let K := dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      Sa Sb (D.sheet l) (stieltjesSpectralPoint u₁ v₁) (dysonForeignRadialCutDiscrepancy DB.graph Sa fC) fW fZ fC
    Integrable K (nativeAnnulusPhaseArmMeasure (r/30) rb (annulusInnerPhaseCell Q isLocal) coreArm foreignArm) ∧
      (∫ p,‖K p‖ ∂nativeAnnulusPhaseArmMeasure (r/30) rb (annulusInnerPhaseCell Q isLocal) coreArm foreignArm) ≤
        (10^18:ℝ)*(Real.log P)^3 := by
  intro rb Q K
  let J := Icc (-(10*r)) (10*r)
  let IC := Icc (-(r/30)) (r/30)
  let IZ := J ∩ {q : ℝ | r ≤ |q|}
  let τ := dysonForeignRadialCutDiscrepancy DB.graph Sa fC
  let KP := annulusPhysicalExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e (D.sheet l) fW fZ fC isLocal
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hLog3 : 1 ≤ (Real.log P)^3 := one_le_pow₀ hLog
  have hHb : 0 < ‖dysonSaddleHessian x u₂ v₂‖ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hrb,hScaleB⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < rb at hrb
  have hOuter (s : ℝ) (hs : s ∈ nativeClosedAnnulusArm rb foreignArm) :
      0 < (if foreignArm then (1:ℝ) else -1)*s ∧ (P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₂ v₂‖*s^2/2 ∧
        ‖dysonSaddleHessian x u₂ v₂‖*s^2/2 ≤ 100*(P^2)⁻¹ := by
    have h := nativeClosedAnnulusArm_parameter_bounds hrb foreignArm hs
    refine ⟨h.1,?_,?_⟩
    · have hSq : rb^2 ≤ s^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hrb.le h.2.1 2
      have hMul := mul_le_mul_of_nonneg_left hSq hHb.le
      nlinarith only [hMul,hScaleB]
    · have hSq : s^2 ≤ (10*rb)^2 := by simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg s) (by positivity : 0 ≤ 10*rb)).mpr h.2.2
      have hMul := mul_le_mul_of_nonneg_left hSq hHb.le
      nlinarith only [hMul,hScaleB]
  have hData : IntegrableOn KP (annulusInnerPhysicalCell r Q isLocal ×ˢ (IC ×ˢ IZ)) threeParameterVolume ∧
      (∫ p in annulusInnerPhysicalCell r Q isLocal ×ˢ (IC ×ˢ IZ),‖KP p‖ ∂threeParameterVolume) ≤
        (10^18:ℝ)*(Real.log P)^3 := by
    cases isLocal
    · have hFar := D.morse_far_descent_annulus_exponential_integrable_bound hv₂ hMass₂ k₁ k₂ hBand₁ hBand₂
        hP hN hT hInv hA hAP hX ha hb hShift G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hr hκ hD₁ hD₂
        hScale hSmall₁ hSmall₂ hCenters l fW fZ fC
      have h := rotate_three_integrable_norm_le IC IZ (Ioi Q)
        (dysonTinyAnnulusFarDescentExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e (D.sheet l) fW fZ fC)
        ((10^18:ℝ)*(Real.log P)^3) hFar.1 hFar.2
      exact h
    · have hLocal := dysonMorse_local_descent_annulus_exponential_integrable_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
        hP hN hT hInv hA hAP hX ha hb hShift G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hr hκ hD₁ hD₂
        hScale hSmall₁ hSmall₂ hCenters fW fZ fC
      have h := assoc_three_integrable_norm_le J IC IZ
        (dysonLocalDescentTinyAnnulusExponentialKernel x t u₁ v₁ u₂ v₂ G₁ G₂ d e fW fZ fC)
        ((10^18:ℝ)*(Real.log P)^3) hLocal.1 (hLocal.2.trans (by nlinarith only [hLog3]))
      exact h
  have h := dyson_annulus_native_arm_transfer_of_physical_integrability x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    (hBand₁.trans_lt (by norm_num : (1/4:ℝ)<1/2)) (hBand₂.trans_lt (by norm_num : (1/4:ℝ)<1/2))
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hκ hr hε hD₁ hD₂ hScale hSmall₁ hSmall₂
    (D.sheet l) (D.sheet_upper l) (D.sheet_phase l) Sa Sb hDiffA hDiffB hUA hUB hPA hPB
    (morseSignedOpenInterval (r/30) coreArm) (nativeClosedAnnulusArm rb foreignArm)
    (measurableSet_morseSignedOpenInterval _ _) (by cases foreignArm <;> exact measurableSet_Icc)
    (by cases coreArm <;> simp) (by cases foreignArm <;> simp)
    (fun _ hs => morseSignedOpenInterval_parameter_bounds coreArm hs) hOuter τ
    (measurable_dysonForeignRadialCutDiscrepancy DB.graph Sa hDiffA.continuous fC)
    (norm_dysonForeignRadialCutDiscrepancy_le_one DB.graph Sa fC) fW fZ fC isLocal hData.1 hData.2
  exact h


theorem DysonDescentGraphPhaseData.native_annulus_cut_phase_integrable_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (Sa Sb : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDiffB : Differentiable ℝ Sb)
    (hUA : ∀ s,0 < (Sa s).im) (hUB : ∀ s,0 < (Sb s).im)
    (hPA : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hPB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (Sa s).re) atBot atBot) (l fW fZ fC : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let N := Icc (-(10*rb)) (10*rb) ∩ {q : ℝ | rb ≤ |q|}
    let T := Icc (-ra) ra ×ˢ (Ioi (0:ℝ) ×ˢ N)
    let K := dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      Sa Sb (D.sheet l) (stieltjesSpectralPoint u₁ v₁) (dysonForeignRadialCutDiscrepancy DB.graph Sa fC) fW fZ fC
    IntegrableOn K T threeParameterVolume ∧
      (∫ p in T,‖K p‖ ∂threeParameterVolume) ≤ (10^20:ℝ)*(Real.log P)^3 := by
  intro ra rb N T K
  let Q := 100*(P^2)⁻¹
  let B := (10^18:ℝ)*(Real.log P)^3
  let IC := Icc (-(ra/30)) (ra/30)
  let TC := IC ×ˢ (Ioi (0:ℝ) ×ˢ N)
  let μ := (volume : Measure ℝ).restrict IC
  let γ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let γL := (volume : Measure ℝ).restrict (Ioo 0 Q)
  let γF := (volume : Measure ℝ).restrict (Ioi Q)
  let ν := (volume : Measure ℝ).restrict N
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hLog3 : 0 ≤ (Real.log P)^3 := pow_nonneg (Real.log_nonneg hP1) _
  obtain ⟨G₁,G₂,d,e,hG₁,hG₂,hSrc₁,hSrc₂,hTarget₁,hTarget₂,hd,hNear,he,hD₁,hD₂,hra,hκ,hScale,hSmall₁,hSmall₂,hCenterSmall⟩ :=
    exists_dyson_source_exponential_annulus_frame x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  obtain ⟨hrb,-⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < ra at hra
  change 0 < rb at hrb
  have hArm (isLocal coreArm foreignArm : Bool) := D.morse_native_annulus_cut_phase_arm_integrable_bound DB
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
    hd hNear he hra hκ hD₁ hD₂ hScale hSmall₁ hSmall₂ hCenterSmall Sa Sb hDiffA hDiffB hUA hUB hPA hPB
    l fW fZ fC isLocal coreArm foreignArm
  have hCell (isLocal : Bool) := native_annulus_phase_integrable_integral_norm_le_four
    (show 0 ≤ ra/30 by positivity) hrb (annulusInnerPhaseCell Q isLocal) K
    (fun coreArm foreignArm => (hArm isLocal coreArm foreignArm).1)
    (fun coreArm foreignArm => (hArm isLocal coreArm foreignArm).2)
  have hLI : Integrable K (μ.prod (γL.prod ν)) := by
    simpa only [μ,γL,ν,IC,N,K,Q,annulusInnerPhaseCell,↓reduceIte,IntegrableOn,threeParameterVolume,Measure.prod_restrict] using (hCell true).1
  have hFI : Integrable K (μ.prod (γF.prod ν)) := by
    simpa only [μ,γF,ν,IC,N,K,Q,annulusInnerPhaseCell,Bool.false_eq_true,↓reduceIte,IntegrableOn,threeParameterVolume,Measure.prod_restrict] using (hCell false).1
  have hLB : (∫ p,‖K p‖ ∂μ.prod (γL.prod ν)) ≤ 4*B := by
    simpa only [μ,γL,ν,IC,N,K,Q,B,annulusInnerPhaseCell,↓reduceIte,threeParameterVolume,Measure.prod_restrict] using (hCell true).2
  have hFB : (∫ p,‖K p‖ ∂μ.prod (γF.prod ν)) ≤ 4*B := by
    simpa only [μ,γF,ν,IC,N,K,Q,B,annulusInnerPhaseCell,Bool.false_eq_true,↓reduceIte,threeParameterVolume,Measure.prod_restrict] using (hCell false).2
  have hMeasure : μ.prod (γ.prod ν)=μ.prod (γL.prod ν)+μ.prod (γF.prod ν) := by
    dsimp only [γ,γL,γF]
    rw [positivePhaseMeasure_eq_local_add_far hQ.le,Measure.add_prod,Measure.prod_add]
  have hTinyI : IntegrableOn K TC threeParameterVolume := by
    change Integrable K _
    rw [show threeParameterVolume.restrict TC=μ.prod (γ.prod ν) by
      dsimp only [threeParameterVolume,TC,μ,γ,ν];rw [Measure.prod_restrict,Measure.prod_restrict]]
    rw [hMeasure]
    exact integrable_add_measure.mpr ⟨hLI,hFI⟩
  have hTinyB : (∫ p in TC,‖K p‖ ∂threeParameterVolume) ≤ 8*B := by
    rw [show threeParameterVolume.restrict TC=μ.prod (γ.prod ν) by
      dsimp only [threeParameterVolume,TC,μ,γ,ν];rw [Measure.prod_restrict,Measure.prod_restrict],hMeasure,
      integral_add_measure hLI.norm hFI.norm]
    linarith only [hLB,hFB]
  have hNMeas : MeasurableSet N := measurableSet_Icc.inter (measurableSet_le measurable_const measurable_abs)
  have hTMeas : MeasurableSet T := measurableSet_Icc.prod (measurableSet_Ioi.prod hNMeas)
  have hSub : TC ⊆ T := by
    intro p hp
    exact ⟨⟨by linarith only [hp.1.1,hra],by linarith only [hp.1.2,hra]⟩,hp.2⟩
  have hZero (p : ThreeParameterPoint) (hp : p ∈ T \ TC) : K p=0 := by
    have hτZero : dysonForeignRadialCutDiscrepancy DB.graph Sa fC p.1=0 := by
      by_contra hNe
      have hSupport := (D.foreign_radial_cut_discrepancy_support DB hP hN hT hInv hA hAP hX ha hb hShift
        Sa hDiffA.continuous hUA hPA hOwn hRight hLeft fC hNe).2
      exact hp.2 ⟨⟨(abs_lt.mp hSupport).1.le,(abs_lt.mp hSupport).2.le⟩,hp.1.2⟩
    simp only [K,dysonNativeExponentialCutPhaseKernel,hτZero,zero_mul]
  refine ⟨hTinyI.of_ae_diff_eq_zero hTMeas.nullMeasurableSet (ae_of_all _ fun p hp => hZero p hp),?_⟩
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero hTMeas hSub (fun p hp => by rw [hZero p hp,norm_zero])]
  exact hTinyB.trans (by dsimp only [B];nlinarith only [hLog3])


end
end AggarwalHuang
