import AggarwalHuang.DysonExponentialCutScaledDistance
import AggarwalHuang.DysonExponentialCutCoreGauge
import AggarwalHuang.DysonOppositeCoreLogDistances
import AggarwalHuang.DysonSameAscentHalfHeightGeometry
import AggarwalHuang.DysonNearFarLogarithmicBudget
import AggarwalHuang.SmallShiftResidueCornerBudget
import AggarwalHuang.DysonSteepInversePhasePair

/-! # All exponential-cut geometry on the actual far/far phase sector -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

structure ExponentialCutFarGeometryData (δ C Lδ L K : ℝ) (w v z : ℂ) : Prop where
  delta_pos : 0 < δ
  gauge : Real.exp C*Real.exp (δ*z.re) ≤ 3
  w_ne : w ≠ z
  w_ne_conj : w ≠ conj z
  v_ne : v ≠ z
  v_ne_conj : v ≠ conj z
  scaled_w : δ*‖w-z‖ ≤ K
  scaled_w_conj : δ*‖w-conj z‖ ≤ K
  scaled_v : δ*‖v-z‖ ≤ K
  scaled_v_conj : δ*‖v-conj z‖ ≤ K
  log_delta : |Real.log δ| ≤ Lδ
  log_w : |Real.log ‖w-z‖| ≤ L
  log_w_conj : |Real.log ‖w-conj z‖| ≤ L
  log_v : |Real.log ‖v-z‖| ≤ L
  log_v_conj : |Real.log ‖v-conj z‖| ≤ L

theorem abs_log_fixed_shift_div_time_le_twelve {P t : ℝ} (hP : 1000000 ≤ P)
    (ht : 0 < t) (hT : t ≤ P) (hInv : t⁻¹ ≤ P) :
    |Real.log ((10000*P^10)⁻¹/t)| ≤ 12*Real.log P := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hΔ : (10000*P^10)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have h := one_le_pow₀ hP1 (n:=10)
    nlinarith only [h])
  have hDen : 1 ≤ 128*P^5 := by
    have h := one_le_pow₀ hP1 (n:=5)
    nlinarith only [h]
  have hDL : (10000*P^10)⁻¹/(128*P^5) ≤ 1 :=
    (div_le_self (by positivity : 0 ≤ (10000*P^10)⁻¹) hDen).trans hΔ
  have hEL : (4*P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hP1])
  obtain ⟨-,-,-,hLog,-,-⟩ := small_shift_residue_corner_log_budget hP ht hT hInv
    hDL (by linarith only [hP1] : (1:ℝ) ≤ 6*P) hEL (by linarith only [hP1] : (1:ℝ) ≤ 6*P)
  exact hLog

theorem dyson_damped_cut_far_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b|=(10000*P^10)⁻¹) (hOrder : b < a)
    (hq : 100*(P^2)⁻¹ ≤ q) (hr : 100*(P^2)⁻¹ ≤ r) {w v z₀ : ℂ}
    (hv : 0 < v.im) (hz₀ : 0 < z₀.im)
    (hW : finiteDysonPhase t a x w=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q:ℂ))
    (hV : finiteDysonPhase t b x v=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(r:ℂ))
    (hZ₀ : finiteDysonPhase t a x z₀=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ))
    (hwIm : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hvIm : Real.sqrt t/8*Real.exp (-4*r) ≤ v.im) :
    let δ := (a-b)/t
    let C := (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re-
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re-δ*(a+b)/2
    ExponentialCutFarGeometryData δ C (dysonNearFarLogConstant P)
      (dysonNearFarLogConstant P+11*(q+r)) (1+(q+r)/4) w v z₀ := by
  intro δ C
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hq0 : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hq
  have hr0 : 0 < r := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hr
  have hGauge : Real.exp C*Real.exp (δ*z₀.re) ≤ 3 :=
    dyson_small_phase_exponential_cut_gauge_le_three x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ k₁
      hBand₁ hP hN hT hInv ha hb hShift.le hε.le le_rfl hz₀ hZ₀
  have hWc : finiteDysonPhase t a x w=dysonCriticalPhase x ht a-(q:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁];exact hW
  have hVc : finiteDysonPhase t b x v=dysonCriticalPhase x ht b+(r:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂];exact hV
  have hZc : finiteDysonPhase t a x z₀=dysonCriticalPhase x ht a+(((P^2)⁻¹:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁];exact hZ₀
  have hScaled := dyson_exponential_cut_scaled_distances_le x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    (by linarith only [hP]) hN hT hInv hA hAP hX ha hb hShift.le hOrder.le hq0.le hr0.le
    hε.le le_rfl hWc hVc hZc
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le (σ:=1) x ht hv₁ hMass₁ k₁
    (by rw [hGraph₁];exact hBand₁) hP (Or.inl rfl) hε.le le_rfl hz₀
    (by rw [hGraph₁];simpa only [Complex.ofReal_one,mul_one] using hZ₀)
  have hIm := Complex.abs_im_le_norm (z₀-stieltjesSpectralPoint u₁ v₁)
  simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hIm
  have hHeight := (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₁ hMass₁ k₁
    (by rw [hGraph₁];exact hBand₁.trans (by norm_num))).le
  have hCoreHeight : Real.sqrt t/8 ≤ z₀.im := by
    linarith only [(abs_le.mp (hIm.trans hSmall)).1,hHeight,hv₁]
  have hCoreHalf : Real.sqrt t/8*Real.exp (-4*(P^2)⁻¹) ≤ z₀.im :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ Real.sqrt t/8)
      (Real.exp_le_one_iff.mpr (by nlinarith only [hε]))).trans hCoreHeight
  have hOpp := dyson_opposite_core_half_height_log_distances x ht hv₁ hMass₁ hP1 hN hT hInv hA hAP hX ha
    hq0.le hε.le (by linarith only [hq0]) hW hZ₀ hwIm hCoreHalf
  have hSame := dyson_same_ascent_core_far_half_height_log_distances x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift.le hε.le le_rfl hr hZc hVc hCoreHalf hvIm
  have hGap := (dyson_mixed_ascent_phase_gap_of_core_and_far_tail x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift.le hε.le le_rfl hr hZc hVc).2
  have hNoV : v ≠ z₀ := by
    intro h
    rw [h,sub_self,norm_zero] at hGap
    linarith only [hGap,hr0]
  have hNoVStar : v ≠ conj z₀ := by
    intro h
    have hIm := congrArg Complex.im h
    simp only [Complex.conj_im] at hIm
    linarith only [hIm,hv,hz₀]
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLog768 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
  have hLog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hδEq : δ=(10000*P^10)⁻¹/t := by
    dsimp only [δ]
    rw [←hShift,abs_of_pos (sub_pos.mpr hOrder)]
  have hδLog : |Real.log δ| ≤ dysonNearFarLogConstant P := by
    have h := abs_log_fixed_shift_div_time_le_twelve hP ht hT hInv
    rw [←hδEq] at h
    unfold dysonNearFarLogConstant
    linarith only [h,hLogP,hLog768,hLog2]
  refine {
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
    log_delta := hδLog
    log_w := ?_
    log_w_conj := ?_
    log_v := ?_
    log_v_conj := ?_ }
  · unfold dysonNearFarLogConstant
    linarith only [hOpp.2.2.1,hq0,hr0,hε1,hLogP,hLog768]
  · unfold dysonNearFarLogConstant
    linarith only [hOpp.2.2.2,hq0,hr0,hε1,hLogP,hLog768,hLog2]
  · have h := hSame.1
    rw [norm_sub_rev z₀ v] at h
    unfold dysonNearFarLogConstant
    linarith only [h,hε1,hq0]
  · have h := hSame.2
    simp only [Complex.star_def] at h
    rw [norm_sub_conj_comm v z₀] at h
    unfold dysonNearFarLogConstant
    linarith only [h,hε1,hq0]

end
end AggarwalHuang
