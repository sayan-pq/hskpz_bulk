import AggarwalHuang.DysonDampedSignedFarFar
import AggarwalHuang.DysonSumCutScaledPairLogBound
import AggarwalHuang.DysonAscentEndpointLogGeometry
import AggarwalHuang.DampedPhaseSeparateDomination
import AggarwalHuang.DampedShiftedLogAnnulusIntegral

/-! # Every reflection choice on the actual reversed intermediate strip -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem dyson_damped_signed_graph_residue_far_annulus_integrable_log_five {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b|=(10000*P^10)⁻¹) (hOrder : b < a)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ q,0 < (Z q).im)
    (hWP : ∀ q,finiteDysonPhase t a x (W q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ r,finiteDysonPhase t b x (Z r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t a x z₀=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ)) (e f : Bool) :
    let T := Ioi (100*(P^2)⁻¹) ×ˢ Ioc ((P^2)⁻¹/10000) (100*(P^2)⁻¹)
    let F := dysonDampedSignedGraphResiduePhaseKernel x t a b W Z (stieltjesSpectralPoint u₁ v₁)
      (stieltjesSpectralPoint u₂ v₂) z₀ e f
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        266747904000000000000000000*Real.exp 2*(Real.log P)^5 := by
  intro T F
  let C := dysonNearFarLogConstant P
  let c := (finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b).re
  let δ := (a-b)/t
  let C₀ := (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re-
    (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re-δ*(a+b)/2
  let A₀ := 36864*Real.exp 2*C^2
  let S : Set (ℝ×ℝ) := {p | p.2 ≠ c}
  let M := S.indicator F
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀];positivity
  have hBand₁' : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := by rw [hGraph₁];exact hBand₁.trans_lt (by norm_num)
  have hBand₂' : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2 := by rw [hGraph₂];exact hBand₂.trans_lt (by norm_num)
  have hZEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₂ hMass₂ k₂ hBand₂' 1 Z hZU
    (fun r => by rw [hGraph₂];simpa only [Complex.ofReal_one,mul_one] using hZP r)
  obtain ⟨hc,hEndLogs⟩ := dyson_ascent_neighbor_endpoint_log_geometry x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le hz₀ hEndpoint Z hZU hZP hZEndpoint
  have hSM : MeasurableSet S := (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hFM : Measurable F := measurable_dysonDampedSignedGraphResiduePhaseKernel x t a b W Z _ _ z₀ e f
  have hMM : Measurable M := hFM.indicator hSM
  have hPoint (p : ℝ×ℝ) (hp : p ∈ T) : ‖M p‖ ≤
      A₀*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
        (C+|Real.log (|p.2-c|)|) := by
    have hq : 0 < p.1 := (by positivity : 0 < 100*(P^2)⁻¹).trans hp.1
    have hr : 0 < p.2 := (by positivity : 0 < (P^2)⁻¹/10000).trans hp.2.1
    by_cases hOff : p.2=c
    · have hpS : p ∉ S := by simpa only [S,mem_setOf_eq] using not_not_intro hOff
      rw [show M p=0 from indicator_of_notMem hpS F,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hA₀ (halfExponentialQuarticPoleWeight_nonneg hq.le))
        (halfExponentialQuarticPoleWeight_nonneg hr.le)) (add_nonneg hC0 (abs_nonneg _))
    · have hpS : p ∈ S := hOff
      rw [show M p=F p from indicator_of_mem hpS F]
      let w := W ⟨p.1,hq⟩
      let v := Z ⟨p.2,hr⟩
      let L := |Real.log (|p.2-c|)|
      have hL : 0 ≤ L := abs_nonneg _
      have hD : 11 ≤ C+L := by linarith only [hC,hL]
      have hWHeight := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁ hBand₁'
        (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) W hWU
        (fun q => by rw [hGraph₁,hWP];push_cast;ring) ⟨p.1,hq⟩
      have hVHeight := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₂ hMass₂ k₂ hBand₂'
        (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) Z hZU
        (fun r => by rw [hGraph₂];simpa only [Complex.ofReal_one,mul_one] using hZP r) ⟨p.2,hr⟩
      have hwIm : Real.sqrt t/8*Real.exp (-4*p.1) ≤ w.im := by
        have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*p.1))
        nlinarith only [hWHeight,h]
      have hvIm : Real.sqrt t/8*Real.exp (-4*p.2) ≤ v.im := by
        have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*p.2))
        nlinarith only [hVHeight,h]
      have hW : finiteDysonPhase t a x w=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(p.1:ℂ) := hWP ⟨p.1,hq⟩
      have hV : finiteDysonPhase t b x v=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(p.2:ℂ) := hZP ⟨p.2,hr⟩
      have hWc : finiteDysonPhase t a x w=dysonCriticalPhase x ht a-(p.1:ℂ) := by
        rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁];exact hW
      have hVc : finiteDysonPhase t b x v=dysonCriticalPhase x ht b+(p.2:ℂ) := by
        rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂];exact hV
      have hEc : finiteDysonPhase t a x z₀=dysonCriticalPhase x ht a+(((P^2)⁻¹:ℝ):ℂ) := by
        rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁];exact hEndpoint
      have hGauge := dyson_small_phase_exponential_cut_gauge_le_three x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ k₁
        hBand₁ hP hN hT hInv ha hb hShift.le hε.le le_rfl hz₀ hEndpoint
      have hScaled := dyson_exponential_cut_scaled_distances_le x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP2
        hN hT hInv hA hAP hX ha hb hShift.le hOrder.le hq.le hr.le hε.le le_rfl hWc hVc hEc
      have hCoreHeight := dyson_small_ascent_point_half_height x ht hv₁ hMass₁ k₁
        (by rw [hGraph₁];exact hBand₁) hP hε.le le_rfl hz₀ (by rw [hGraph₁];exact hEndpoint)
      have hCoreHalf : Real.sqrt t/8*Real.exp (-4*(P^2)⁻¹) ≤ z₀.im :=
        (mul_le_of_le_one_right (by positivity : 0 ≤ Real.sqrt t/8)
          (Real.exp_le_one_iff.mpr (by nlinarith only [hε]))).trans hCoreHeight
      have hOpp := dyson_opposite_core_half_height_log_distances x ht hv₁ hMass₁ hP1 hN hT hInv hA hAP hX ha
        hq.le hε.le (by linarith only [hq]) hW hEndpoint hwIm hCoreHalf
      have hLogsV := hEndLogs ⟨p.2,hr⟩ hOff
      have hNoV : v ≠ z₀ := by
        intro h
        have he : c=p.2 := by
          dsimp only [c]
          rw [←h,hV,dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂,add_sub_cancel_left,Complex.ofReal_re]
        exact hOff he.symm
      have hNoVStar : v ≠ conj z₀ := by
        intro h
        have he := congrArg Complex.im h
        simp only [Complex.conj_im] at he
        have hVU := hZU ⟨p.2,hr⟩
        linarith only [he,hVU,hz₀]
      have hδEq : δ=(10000*P^10)⁻¹/t := by
        dsimp only [δ];rw [←hShift,abs_of_pos (sub_pos.mpr hOrder)]
      have hδLog : |Real.log δ| ≤ C := by
        have h := abs_log_fixed_shift_div_time_le_twelve hP ht hT hInv
        rw [←hδEq] at h
        dsimp only [C,dysonNearFarLogConstant]
        have hLogP := Real.log_nonneg hP1
        have hLog768 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 768)
        have hLog2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
        linarith only [h,hLogP,hLog768,hLog2]
      have hLogP := Real.log_nonneg hP1
      have hLog768 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 768)
      have hLog2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      have hData : ExponentialCutFarGeometryData δ C₀ (C+L) (C+L+11*(p.1+p.2)) (1+(p.1+p.2)/4) w v z₀ := {
        delta_pos := div_pos (sub_pos.mpr hOrder) ht
        gauge := hGauge
        w_ne := sub_ne_zero.mp (norm_ne_zero_iff.mp hOpp.1.ne')
        w_ne_conj := sub_ne_zero.mp (norm_ne_zero_iff.mp hOpp.2.1.ne')
        v_ne := hNoV
        v_ne_conj := hNoVStar
        scaled_w := hScaled.1
        scaled_w_conj := hScaled.2.1
        scaled_v := hScaled.2.2.1
        scaled_v_conj := hScaled.2.2.2
        log_delta := by linarith only [hδLog,hL]
        log_w := by dsimp only [C,dysonNearFarLogConstant];linarith only [hOpp.2.2.1,hq,hr,hε1,hLogP,hLog768,hL]
        log_w_conj := by dsimp only [C,dysonNearFarLogConstant];linarith only [hOpp.2.2.2,hq,hr,hε1,hLogP,hLog768,hLog2,hL]
        log_v := by linarith only [hLogsV.1,hq]
        log_v_conj := by linarith only [hLogsV.2,hq,hL] }
      have hPair := dyson_positive_sum_cut_scaled_pair_uniform_log_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
        (by rw [hGraph₁];exact hBand₁) (by rw [hGraph₂];exact hBand₂) hP2 hN hT hInv hA hAP hX
        (by rw [hGraph₁];exact ha) (by rw [hGraph₂];exact hb) (by rw [hGraph₁,hGraph₂];exact hShift.le)
        hq hr (by have hqp : 100*(P^2)⁻¹ < p.1 := hp.1;linarith only [hqp,hr,hε])
        (by rw [hGraph₁];exact hW) (by rw [hGraph₂];exact hV) hwIm hvIm
      rw [hGraph₁,hGraph₂] at hPair
      have hWc' : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(((-1)*p.1:ℝ):ℂ) := by
        simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hWc
      have hVc' : finiteDysonPhase t b x v=dysonCriticalPhase x ht b-(((-1)*p.2:ℝ):ℂ) := by
        simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hVc
      have hDistances := dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
        hP1 hN hT hInv hA hAP hX ha hb hShift.le hq.le hr.le
        (by have hqp : 100*(P^2)⁻¹ < p.1 := hp.1;linarith only [hqp,hr,hε])
        (by norm_num : |(-1:ℝ)|=1) hWc' hVc' hwIm hvIm
      have hPhase : (finiteDysonPhase t a x w-finiteDysonPhase t b x v-((δ*(a+b)/2:ℝ):ℂ)).re=C₀-p.1-p.2 := by
        dsimp only [C₀];rw [hW,hV];simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re];ring
      have h := norm_dysonDampedSignedGraphResiduePointKernel_le_separate_half_quartic x hC hD hq hr
        (hWU ⟨p.1,hq⟩) (hZU ⟨p.2,hr⟩) hDistances.1 hData hPhase hPair e f
      have hFPoint : F p=dysonDampedSignedGraphResiduePointKernel x t a b e f z₀ w v := by
        dsimp only [F];rw [dysonDampedSignedGraphResiduePhaseKernel,positiveCurveExtension_of_pos W _ hq,
          positiveCurveExtension_of_pos Z _ hr]
      rw [hFPoint]
      exact h.trans_eq (by dsimp only [A₀,L];ring)
  obtain ⟨hMI,hMB⟩ := damped_shiftedLog_annulus_integrable_integral_norm_le hP hc.1 hc.2.1 hc.2.2.2 hC0
    (dysonNearFarLogConstant_bounds hP2).2 hA₀ M hMM.aestronglyMeasurable hPoint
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
    (by positivity : 0 ≤ 72360000000000*36864*Real.exp 2*(Real.log P)^3)
  refine ⟨hMI.congr hAE,?_⟩
  rw [hNormEq]
  dsimp only [A₀] at hMB
  nlinarith only [hMB,hScale]

end
end AggarwalHuang
