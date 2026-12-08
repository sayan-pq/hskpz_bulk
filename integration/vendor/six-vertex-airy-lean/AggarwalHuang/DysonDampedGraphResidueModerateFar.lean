import AggarwalHuang.DysonDampedGraphResiduePositiveFarPointwise
import AggarwalHuang.HalfExponentialQuarticPairMajorant

/-! # Actual moderate-descent and far-ascent logarithmic integration -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_damped_graph_residue_moderate_far_integrable_log_five {m : ℕ} (x : Fin (m+1) → ℝ)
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
    (hEndpoint : finiteDysonPhase t a x z₀=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ)) :
    let T := Ioi ((P^2)⁻¹/10000) ×ˢ Ioi (100*(P^2)⁻¹)
    let F := dysonDampedGraphResiduePhaseKernel x t a b W Z (stieltjesSpectralPoint u₁ v₁)
      (stieltjesSpectralPoint u₂ v₂) z₀
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        5308416000000000000000000*Real.exp 2*(Real.log P)^5 := by
  intro T F
  let ε := (P^2)⁻¹
  let B := Ioi (((100*P)^2)⁻¹) ×ˢ Ioi (((100*P)^2)⁻¹)
  let C := dysonNearFarLogConstant P
  let A₀ := 36864*Real.exp 2*C^3
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hScaledP : 2 ≤ 100*P := by linarith only [hP]
  have hBaseEq : ((100*P)^2)⁻¹=ε/10000 := by
    dsimp only [ε]
    field_simp
    ring
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀];positivity
  have hTMeas : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioi
  have hFMeas : Measurable F := measurable_dysonDampedGraphResiduePhaseKernel x t a b W Z _ _ z₀
  have hMaskMeas : Measurable (T.indicator F) := hFMeas.indicator hTMeas
  have hPoint (p : ℝ × ℝ) (hp : p ∈ T) :
      ‖F p‖ ≤ A₀*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2 := by
    have hp₁ : 0 < p.1 := (by dsimp only [ε] at hε;linarith only [hε] : 0 < (P^2)⁻¹/10000).trans hp.1
    have hp₂ : 0 < p.2 := (by dsimp only [ε] at hε;linarith only [hε] : 0 < 100*(P^2)⁻¹).trans hp.2
    have hHeightW := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁
      (by rw [hGraph₁];exact hBand₁.trans_lt (by norm_num))
      (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) W hWU
      (fun q => by rw [hGraph₁,hWP];push_cast;ring) ⟨p.1,hp₁⟩
    have hHeightZ := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₂ hMass₂ k₂
      (by rw [hGraph₂];exact hBand₂.trans_lt (by norm_num))
      (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) Z hZU
      (fun r => by rw [hGraph₂,hZP];push_cast;ring) ⟨p.2,hp₂⟩
    have hLowerW : Real.sqrt t/8*Real.exp (-4*p.1) ≤ (W ⟨p.1,hp₁⟩).im := by
      have hNonneg := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*p.1))
      nlinarith only [hHeightW,hNonneg]
    have hLowerZ : Real.sqrt t/8*Real.exp (-4*p.2) ≤ (Z ⟨p.2,hp₂⟩).im := by
      have hNonneg := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*p.2))
      nlinarith only [hHeightZ,hNonneg]
    dsimp only [F]
    rw [dysonDampedGraphResiduePhaseKernel_eq_pointKernel,
      positiveCurveExtension_of_pos W _ hp₁,positiveCurveExtension_of_pos Z _ hp₂]
    exact dyson_damped_graph_residue_positive_far_pointwise_bound x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hOrder hp₁ hp.2.le
      (hZU ⟨p.2,hp₂⟩) hz₀ (hWP ⟨p.1,hp₁⟩) (hZP ⟨p.2,hp₂⟩) hEndpoint hLowerW hLowerZ
  have hDom (p : ℝ × ℝ) (hp : p ∈ B) :
      ‖T.indicator F p‖ ≤ A₀*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2 := by
    by_cases hpt : p ∈ T
    · rw [indicator_of_mem hpt]
      exact hPoint p hpt
    · rw [indicator_of_notMem hpt,norm_zero]
      exact mul_nonneg (mul_nonneg hA₀ (halfExponentialQuarticPoleWeight_nonneg ((by positivity : 0 < ((100*P)^2)⁻¹).trans hp.1).le))
        (halfExponentialQuarticPoleWeight_nonneg ((by positivity : 0 < ((100*P)^2)⁻¹).trans hp.2).le)
  obtain ⟨hI,hBound⟩ := halfExponentialQuarticPair_integrable_integral_norm_le hScaledP hA₀
    hMaskMeas.aestronglyMeasurable hDom
  have hSub : T ⊆ B := by
    intro p hp
    change _ < p.1 ∧ _ < p.2
    rw [hBaseEq]
    have hε100 : ε/10000 ≤ 100*(P^2)⁻¹ := by dsimp only [ε];linarith only [hε]
    exact ⟨hp.1,hε100.trans_lt hp.2⟩
  have hIT := hI.mono_set hSub
  have hAE : T.indicator F=ᵐ[(((volume : Measure ℝ).prod volume).restrict T)] F := by
    filter_upwards [ae_restrict_mem hTMeas] with p hp
    exact indicator_of_mem hp F
  have hBT := setIntegral_mono_set hI.norm (Filter.Eventually.of_forall fun p => norm_nonneg (T.indicator F p)) hSub.eventuallyLE
  have hEq : (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume))=
      ∫ p in T,‖T.indicator F p‖ ∂((volume : Measure ℝ).prod volume) := by
    apply integral_congr_ae
    filter_upwards [hAE] with p hp
    rw [hp]
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hLogScaled : Real.log (100*P) ≤ 2*Real.log P := by
    rw [Real.log_mul (by norm_num) hP0.ne']
    have h := Real.log_le_log (by norm_num : (0:ℝ)<100) (by linarith only [hP] : 100 ≤ P)
    linarith only [h]
  have hLogSquare := (sq_le_sq₀ (Real.log_nonneg (by linarith only [hP] : 1 ≤ 100*P))
    (by positivity : 0 ≤ 2*Real.log P)).mpr hLogScaled
  have hMoment := mul_le_mul_of_nonneg_left hLogSquare
    (by positivity : 0 ≤ 36000000*A₀)
  have hFinal := (hEq.trans_le (hBT.trans hBound)).trans hMoment
  have hCup : C ≤ 10000*Real.log P := (dysonNearFarLogConstant_bounds hP2).2
  have hCube := pow_le_pow_left₀ hC0 hCup 3
  have hScale := mul_le_mul_of_nonneg_left hCube
    (by positivity : 0 ≤ 4*36000000*36864*Real.exp 2*(Real.log P)^2)
  refine ⟨hIT.congr hAE,hFinal.trans ?_⟩
  dsimp only [A₀]
  nlinarith only [hScale]

end
end AggarwalHuang
