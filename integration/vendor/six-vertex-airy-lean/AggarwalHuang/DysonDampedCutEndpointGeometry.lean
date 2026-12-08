import AggarwalHuang.DysonDampedGraphResidueFarAnnulus

/-! # Exact endpoint-cut geometry on all positive phase pairs off one null slice -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_damped_cut_fixed_endpoint_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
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
    let c := (finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b).re
    let δ := (a-b)/t
    let C := dysonNearFarLogConstant P
    let C₀ := (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re-
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re-δ*(a+b)/2
    ((P^2)⁻¹/2 ≤ c ∧ c ≤ 2*(P^2)⁻¹ ∧ 0 < c ∧ c ≤ 1) ∧
      ∀ q r : Ioi (0:ℝ), r.val ≠ c →
        ExponentialCutFarGeometryData δ C₀ (C+|Real.log (|r.val-c|)|)
          (C+|Real.log (|r.val-c|)|+11*(q.val+r.val)) (1+(q.val+r.val)/4) (W q) (Z r) z₀ := by
  intro c δ C C₀
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hBand₁' : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := by rw [hGraph₁];exact hBand₁.trans_lt (by norm_num)
  have hBand₂' : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2 := by rw [hGraph₂];exact hBand₂.trans_lt (by norm_num)
  have hZEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₂ hMass₂ k₂ hBand₂' 1 Z hZU
    (fun r => by rw [hGraph₂];simpa only [Complex.ofReal_one,mul_one] using hZP r)
  obtain ⟨hc,hEndLogs⟩ := dyson_ascent_neighbor_endpoint_log_geometry x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le hz₀ hEndpoint Z hZU hZP hZEndpoint
  refine ⟨hc,?_⟩
  intro q r hOff
  have hq : 0 < q.val := q.property
  have hr : 0 < r.val := r.property
  let w := W q
  let v := Z r
  let L := |Real.log (|r.val-c|)|
  have hL : 0 ≤ L := abs_nonneg _
  have hD : 11 ≤ C+L := by linarith only [hC,hL]
  have hWHeight := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁ hBand₁'
    (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) W hWU
    (fun q => by rw [hGraph₁,hWP];push_cast;ring) ⟨q.val,hq⟩
  have hVHeight := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₂ hMass₂ k₂ hBand₂'
    (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) Z hZU
    (fun r => by rw [hGraph₂];simpa only [Complex.ofReal_one,mul_one] using hZP r) ⟨r.val,hr⟩
  have hwIm : Real.sqrt t/8*Real.exp (-4*q.val) ≤ w.im := by
    have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*q.val))
    nlinarith only [hWHeight,h]
  have hvIm : Real.sqrt t/8*Real.exp (-4*r.val) ≤ v.im := by
    have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*r.val))
    nlinarith only [hVHeight,h]
  have hW : finiteDysonPhase t a x w=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ) := hWP ⟨q.val,hq⟩
  have hV : finiteDysonPhase t b x v=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ) := hZP ⟨r.val,hr⟩
  have hWc : finiteDysonPhase t a x w=dysonCriticalPhase x ht a-(q.val:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁];exact hW
  have hVc : finiteDysonPhase t b x v=dysonCriticalPhase x ht b+(r.val:ℂ) := by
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
  have hLogsV := hEndLogs ⟨r.val,hr⟩ hOff
  have hNoV : v ≠ z₀ := by
    intro h
    have he : c=r.val := by
      dsimp only [c]
      rw [←h,hV,dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂,add_sub_cancel_left,Complex.ofReal_re]
    exact hOff he.symm
  have hNoVStar : v ≠ conj z₀ := by
    intro h
    have he := congrArg Complex.im h
    simp only [Complex.conj_im] at he
    have hVU := hZU ⟨r.val,hr⟩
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
  exact (show ExponentialCutFarGeometryData δ C₀ (C+L) (C+L+11*(q.val+r.val)) (1+(q.val+r.val)/4) w v z₀ from {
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
    log_v_conj := by linarith only [hLogsV.2,hq,hL] })

end
end AggarwalHuang
