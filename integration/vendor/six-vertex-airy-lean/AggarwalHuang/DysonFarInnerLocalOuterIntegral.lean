import AggarwalHuang.DysonFarInnerLocalOuterPoint
import AggarwalHuang.DysonMorseSingleCutPoleMoment
import AggarwalHuang.ThreeParameterJacobian
import AggarwalHuang.DysonBandPhaseCriticalEndpoint

/-! # Genuine original GR integration when only the inner descent is far -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000

theorem dyson_far_inner_local_outer_integrable_integral_le_log_three {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P cL : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₂ v₂| ≤ P) (hb : |dysonGraphEdge t x u₁ v₁| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P) (G : VerticalGraph)
    (hEven : ∀ y,(G.path (-y)).re=(G.path y).re) (hLine : cL < -(3*P))
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (eW f₁ f₂ : Bool) :
    let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂)
    let K := dysonFarInnerLocalOuterKernel x G t (dysonGraphEdge t x u₂ v₂)
      (dysonGraphEdge t x u₁ v₁) cL W₀ F.leftChart F.rightChart F.leftDirection F.rightDirection eW f₁ f₂
    let J := Icc (-(10*F.radius)) (10*F.radius)
    let S := Ioi (100*(P^2)⁻¹) ×ˢ (J ×ˢ J)
    IntegrableOn K S threeParameterVolume ∧
      (∫ p in S,‖K p‖ ∂threeParameterVolume) ≤ 1000000000000000000000*(Real.log P)^3 := by
  intro W₀ K J S
  let r := F.radius
  let ρ := 10*r
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
  let μO := μ.prod μ
  let Z₁ := dysonMorseRay F.leftChart (I*F.leftDirection)
  let Z₂ := dysonMorseRay F.rightChart (I*F.rightDirection)
  let Cut := fun p : ℝ×ℝ => graphCutPoleWeight G (Z₁ p.1) (Z₂ p.2)
  let R := fun p : ℝ×ℝ => 1000/r+3*Cut p
  let C := 300000000000*(Real.log P)^2/r
  have hr : 0 < r := F.radius_pos
  have hρ : 0 < ρ := by dsimp only [ρ];positivity
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hL : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hMeasure : threeParameterVolume.restrict S=ν.prod μO := by
    dsimp only [threeParameterVolume,S,ν,μO,μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
  have hGraphHessian : dysonSaddleHessian x u₁ v₁*F.leftDirection^2=
      -(‖dysonSaddleHessian x u₁ v₁‖:ℂ) := by rw [F.left_hessian,F.coefficient_eq]
  obtain ⟨hCut,hCutB⟩ := dysonMorse_single_cut_ascent_pole_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    F.leftChart F.rightChart F.left_map F.right_map F.left_source F.right_source F.left_target F.right_target
    F.left_unit F.directions_near F.right_norm hGraphHessian hρ F.local_left F.local_right F.centers G hGraph
  have hCutI : Integrable Cut μO := by
    simpa only [Cut,Z₁,Z₂,μO,μ,Measure.prod_restrict,J,ρ,r,IntegrableOn] using hCut
  have hCutB' : (∫ p,Cut p ∂μO) ≤ 1250*ρ := by
    simpa only [Cut,Z₁,Z₂,μO,μ,Measure.prod_restrict,J,ρ,r] using hCutB
  have hConstI : Integrable (fun _ : ℝ×ℝ => (1000/r:ℝ)) μO := integrable_const _
  have hRI : Integrable R μO := hConstI.add (hCutI.const_mul 3)
  have hRNonneg (p : ℝ×ℝ) : 0 ≤ R p := by
    have h := graphCutPoleWeight_nonneg G (Z₁ p.1) (Z₂ p.2)
    dsimp only [R,Cut]
    positivity
  have hConstMass : (∫ _ : ℝ×ℝ,(1000/r:ℝ) ∂μO)=(1000/r)*(2*ρ)^2 := by
    dsimp only [μO,μ]
    rw [Measure.prod_restrict,integral_const]
    simp only [measureReal_restrict_apply MeasurableSet.univ,univ_inter,measureReal_prod_prod,smul_eq_mul]
    rw [show J=Icc (-ρ) ρ from rfl,Real.volume_real_Icc_of_le (neg_le_self hρ.le)]
    ring
  have hRB : (∫ p,R p ∂μO) ≤ 437500*r := by
    change (∫ p,1000/r+3*Cut p ∂μO) ≤ _
    rw [integral_add hConstI (hCutI.const_mul 3),integral_const_mul,hConstMass]
    have h := mul_le_mul_of_nonneg_left hCutB' (by norm_num : (0:ℝ) ≤ 3)
    have hExact : (1000/r)*(2*ρ)^2+3*(1250*ρ)=437500*r := by dsimp only [ρ];field_simp;ring
    exact (add_le_add_right h _).trans_eq hExact
  have hGFull := (halfExponentialQuarticPoleWeight_integrable_integral_le hε hε1).1
  have hCutoff : (P^2)⁻¹ ≤ 100*(P^2)⁻¹ := by linarith only [hε]
  have hGI : Integrable halfExponentialQuarticPoleWeight ν :=
    hGFull.mono_set (fun _ hq => hCutoff.trans_lt hq)
  have hGB : (∫ q,halfExponentialQuarticPoleWeight q ∂ν) ≤ 6000*Real.log P := by
    have hNonneg : ∀ᵐ q ∂volume.restrict (Ioi ((P^2)⁻¹)),0 ≤ halfExponentialQuarticPoleWeight q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le
    exact (setIntegral_mono_set hGFull hNonneg
      (Filter.Eventually.of_forall fun _ hq => hCutoff.trans_lt hq)).trans
        (halfExponentialQuarticPoleWeight_integral_le_log hP2)
  let Env := fun p : ℝ×(ℝ×ℝ) => C*halfExponentialQuarticPoleWeight p.1*R p.2
  have hEnvI : Integrable Env (ν.prod μO) := by
    convert (hGI.mul_prod hRI).const_mul C using 1
    funext p
    dsimp only [Env]
    ring
  have hd : ‖I*F.leftDirection‖ ≤ (8/7:ℝ) := by rw [norm_mul,norm_I,F.left_unit];norm_num
  have he : ‖I*F.rightDirection‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using F.right_norm
  have hZ₁C : ContinuousOn Z₁ J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ F.leftChart F.left_map F.left_source
    F.left_target hd F.local_left id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZ₂C : ContinuousOn Z₂ J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ F.rightChart F.right_map F.right_source
    F.right_target he F.local_right id continuous_id (fun _ hp => abs_le.mpr hp)
  let E₁ := J.piecewise Z₁ (fun _ => (0:ℂ))
  let E₂ := J.piecewise Z₂ (fun _ => (0:ℂ))
  have hE₁ : Measurable E₁ := hZ₁C.measurable_piecewise continuousOn_const measurableSet_Icc
  have hE₂ : Measurable E₂ := hZ₂C.measurable_piecewise continuousOn_const measurableSet_Icc
  have hWM : Measurable W₀ := measurable_positiveComplexCurveExtension W _
  have hMapM : Measurable (fun p : ℝ×(ℝ×ℝ) => (W₀ p.1,(E₁ p.2.1,E₂ p.2.2))) :=
    (hWM.comp measurable_fst).prodMk ((hE₁.comp measurable_snd.fst).prodMk (hE₂.comp measurable_snd.snd))
  have hPointM := (measurable_dysonSignedOriginalGraphResiduePointKernel x G t
    (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) cL eW f₁ f₂).comp hMapM
  have hVelM : Measurable (fun p : ℝ×(ℝ×ℝ) =>
      dysonConjugateIf eW (-(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ p.1))⁻¹)*
        dysonConjugateIf f₁ (deriv Z₁ p.2.1)*dysonConjugateIf f₂ (deriv Z₂ p.2.2)) := by
    have hD := measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)
    have hD₁ := measurable_deriv Z₁
    have hD₂ := measurable_deriv Z₂
    exact (((continuous_dysonConjugateIf eW).measurable.comp
      (((hD.comp hWM).comp measurable_fst).inv.neg)).mul
        ((continuous_dysonConjugateIf f₁).measurable.comp (hD₁.comp measurable_snd.fst))).mul
          ((continuous_dysonConjugateIf f₂).measurable.comp (hD₂.comp measurable_snd.snd))
  have hAE : ∀ᵐ p : ℝ×(ℝ×ℝ) ∂ν.prod μO,p ∈ S := by rw [←hMeasure];exact ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_Icc.prod measurableSet_Icc))
  have hKM : AEStronglyMeasurable K (ν.prod μO) := by
    apply (hVelM.mul hPointM).aestronglyMeasurable.congr
    filter_upwards [hAE] with p hp
    simp only [Pi.mul_apply, Function.comp_def, K, dysonFarInnerLocalOuterKernel,
      E₁, E₂, Z₁, Z₂, Prod.fst, Prod.snd, Set.piecewise, if_pos hp.2.1, if_pos hp.2.2]
  have hNegativePhase (z : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W z)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        (z.val:ℂ)*((-1:ℝ):ℂ) := by rw [hWP];push_cast;ring
  have hDom : ∀ᵐ p : ℝ×(ℝ×ℝ) ∂ν.prod μO,‖K p‖ ≤ Env p := by
    filter_upwards [hAE] with p hp
    have hq : 0 < p.1 := (by positivity : 0 < 100*(P^2)⁻¹).trans hp.1
    have hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W₀ p.1)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(p.1:ℂ) := by
      rw [show W₀ p.1=W ⟨p.1,hq⟩ from positiveCurveExtension_of_pos W _ hq]
      exact hWP _
    have hHeight := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₂ hMass₂ k₂
      (hBand₂.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1)
      W hWU hNegativePhase ⟨p.1,hq⟩
    have hHeight' : Real.sqrt t/8*Real.exp (-4*p.1) ≤ (W₀ p.1).im := by
      rw [show W₀ p.1=W ⟨p.1,hq⟩ from positiveCurveExtension_of_pos W _ hq]
      exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] : Real.sqrt t/8 ≤ Real.sqrt t/4)
        (Real.exp_nonneg _)).trans hHeight
    exact dyson_far_inner_local_outer_point_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift F G hEven hLine (abs_le.mpr hp.2.1) (abs_le.mpr hp.2.2)
      hp.1.le hPhase hHeight' eW f₁ f₂
  have hI : Integrable K (ν.prod μO) := hEnvI.mono' hKM hDom
  have hBound := integral_mono_ae hI.norm hEnvI hDom
  have hEnvEq : (∫ p,Env p ∂ν.prod μO)=C*(∫ q,halfExponentialQuarticPoleWeight q ∂ν)*(∫ p,R p ∂μO) := by
    rw [show Env=(fun p : ℝ×(ℝ×ℝ) => C*(halfExponentialQuarticPoleWeight p.1*R p.2)) by funext p;ring,
      integral_const_mul,integral_prod_mul]
    ring
  rw [hEnvEq] at hBound
  have hC0 : 0 ≤ C := by dsimp only [C];positivity
  have hG0 : 0 ≤ (∫ q,halfExponentialQuarticPoleWeight q ∂ν) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact halfExponentialQuarticPoleWeight_nonneg ((by positivity : 0 < 100*(P^2)⁻¹).trans hq).le
  have hRate := mul_le_mul (mul_le_mul_of_nonneg_left hGB hC0) hRB
    (integral_nonneg hRNonneg) (by positivity : 0 ≤ C*(6000*Real.log P))
  have hFinal : (∫ p,‖K p‖ ∂ν.prod μO) ≤ 1000000000000000000000*(Real.log P)^3 := by
    apply hBound.trans (hRate.trans _)
    have hExact : C*(6000*Real.log P)*(437500*r)=787500000000000000000*(Real.log P)^3 := by
      dsimp only [C];field_simp;ring
    rw [hExact]
    nlinarith only [pow_nonneg hL 3]
  refine ⟨?_,?_⟩
  · change Integrable K (threeParameterVolume.restrict S)
    rwa [hMeasure]
  · rwa [hMeasure]

end
end AggarwalHuang
