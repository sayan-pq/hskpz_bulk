import AggarwalHuang.DysonUndampedEndpointGeometry
import AggarwalHuang.UndampedPhaseDomination
import AggarwalHuang.DampedShiftedLogAnnulusIntegral

/-! # The principal endpoint kernel on the far-descent ascent annulus -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem dyson_undamped_signed_graph_residue_far_annulus_integrable_log_eight {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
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
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) (e f : Bool) :
    let T := Ioi (100*(P^2)⁻¹) ×ˢ Ioc ((P^2)⁻¹/10000) (100*(P^2)⁻¹)
    let F := dysonUndampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁) W Z
      (stieltjesSpectralPoint u₁ v₁) z₀ e f
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        1000000000000000000000000000000*(Real.log P)^8 := by
  intro T F
  let C := dysonNearFarLogConstant P
  let c := (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀-
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)).re
  let S : Set (ℝ×ℝ) := {p | p.2 ≠ c}
  let M := S.indicator F
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  obtain ⟨hc,hCut⟩ := dyson_undamped_endpoint_log_geometry x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint hz₀ hZ₀
  have hSM : MeasurableSet S := (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hFM : Measurable F := measurable_dysonUndampedSignedGraphResiduePhaseKernel x t _ W Z _ z₀ e f
  have hMM : Measurable M := hFM.indicator hSM
  have hPoint (p : ℝ×ℝ) (hp : p ∈ T) : ‖M p‖ ≤
      (8192*C^2)*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
        (C+|Real.log (|p.2-c|)|) := by
    have hq : 0 < p.1 := (by positivity : 0 < 100*(P^2)⁻¹).trans hp.1
    have hr : 0 < p.2 := (by positivity : 0 < (P^2)⁻¹/10000).trans hp.2.1
    by_cases hOff : p.2=c
    · have hpS : p ∉ S := by simpa only [S,mem_setOf_eq] using not_not_intro hOff
      rw [show M p=0 from indicator_of_notMem hpS F,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (halfExponentialQuarticPoleWeight_nonneg hq.le))
        (halfExponentialQuarticPoleWeight_nonneg hr.le)) (by positivity)
    · rw [show M p=F p from indicator_of_mem hOff F]
      let w := W ⟨p.1,hq⟩
      let v := Z ⟨p.2,hr⟩
      let a := dysonGraphEdge t x u₁ v₁
      have hW := hWPhase ⟨p.1,hq⟩
      have hV := hZPhase ⟨p.2,hr⟩
      have hD : 0 < ‖w-v‖ := by
        apply norm_pos_iff.mpr
        apply sub_ne_zero.mpr
        intro he
        have h := congrArg (finiteDysonPhase t a x) he
        change finiteDysonPhase t a x w=finiteDysonPhase t a x v at h
        rw [hW,hV] at h
        have hR := congrArg Complex.re h
        simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hR
        linarith only [hR,hq,hr]
      have hWHeight := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁
        (hBand₁.trans_lt (by norm_num)) (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) W hWUpper
        (fun q => by rw [hWPhase];push_cast;ring) ⟨p.1,hq⟩
      have hVHeight := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁
        (hBand₁.trans_lt (by norm_num)) (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) Z hZUpper
        (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZPhase q) ⟨p.2,hr⟩
      have hwIm : Real.sqrt t/8*Real.exp (-4*p.1) ≤ w.im := by
        have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*p.1))
        nlinarith only [hWHeight,h]
      have hvIm : Real.sqrt t/8*Real.exp (-4*p.2) ≤ v.im := by
        have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*p.2))
        nlinarith only [hVHeight,h]
      have hPair := dyson_positive_sum_cut_scaled_pair_uniform_log_bound x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁
        hBand₁ hBand₁ hP2 hN hT hInv hA hAP hX ha ha (by simp;positivity) hq hr
        (by have hpq : 100*(P^2)⁻¹ < p.1 := hp.1;linarith only [hpq,hr,hε]) hW hV hwIm hvIm
      have hPhase : (finiteDysonPhase t a x w-finiteDysonPhase t a x v).re= -p.1-p.2 := by
        rw [hW,hV]
        simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
        ring
      have hB := hCut ⟨p.1,hq⟩ ⟨p.2,hr⟩ hOff e f
      have hNorm := norm_dysonUndampedSignedGraphResiduePointKernel_le x (hWUpper ⟨p.1,hq⟩)
        (hZUpper ⟨p.2,hr⟩) hD hPhase (le_rfl : ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ ≤ _)
      have hDom := undamped_phase_shifted_log_half_quartic_domination hC hq hr
        (by positivity : 0 ≤ ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*‖(deriv (finiteDysonPhase t a x) v)⁻¹‖/‖w-v‖^2)
        (norm_nonneg (rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀)) (abs_nonneg _)
        (by convert hPair using 1; dsimp only [w,v,a,C]; ring) hB
      have hFPoint : F p=dysonUndampedSignedGraphResiduePointKernel x t a e f z₀ w v := by
        dsimp only [F,dysonUndampedSignedGraphResiduePhaseKernel]
        rw [positiveCurveExtension_of_pos W _ hq,positiveCurveExtension_of_pos Z _ hr]
      rw [hFPoint]
      exact hNorm.trans hDom
  obtain ⟨hMI,hMB⟩ := damped_shiftedLog_annulus_integrable_integral_norm_le hP hc.1 hc.2.1 hc.2.2.2 hC0
    (dysonNearFarLogConstant_bounds hP2).2 (by positivity : 0 ≤ 8192*C^2) M hMM.aestronglyMeasurable hPoint
  have hAE : M=ᵐ[(((volume : Measure ℝ).prod volume).restrict T)] F := by
    have hNe₀ : ∀ᵐ r : ℝ ∂volume,r ≠ c := by
      rw [ae_iff]
      simp only [not_ne_iff]
      change volume ({c} : Set ℝ)=0
      exact measure_singleton c
    have hNe : ∀ᵐ p : ℝ×ℝ ∂(volume : Measure ℝ).prod volume,p.2 ≠ c :=
      Measure.quasiMeasurePreserving_snd.ae hNe₀
    filter_upwards [ae_restrict_of_ae hNe] with p hp
    exact indicator_of_mem hp F
  have hNormEq : (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume))=
      ∫ p in T,‖M p‖ ∂((volume : Measure ℝ).prod volume) := by
    apply integral_congr_ae
    filter_upwards [hAE] with p hp
    rw [hp]
  have hCup : C ≤ 10000*Real.log P := (dysonNearFarLogConstant_bounds hP2).2
  have hSq := (sq_le_sq₀ hC0 (by positivity : 0 ≤ 10000*Real.log P)).mpr hCup
  have hScale := mul_le_mul_of_nonneg_left hSq
    (by positivity : 0 ≤ 72360000000000*8192*(Real.log P)^3)
  have hL : (1/2:ℝ) ≤ Real.log P := dyson_log_two_le_log_count hP2
  have hPow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hL 3
  have hPow' := mul_le_mul_of_nonneg_right hPow (pow_nonneg hLogP0 5)
  have hL8 : 0 ≤ (Real.log P)^8 := pow_nonneg hLogP0 8
  refine ⟨hMI.congr hAE,?_⟩
  rw [hNormEq]
  nlinarith only [hMB,hScale,hPow',hL8]

end
end AggarwalHuang
