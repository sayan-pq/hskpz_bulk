import AggarwalHuang.DysonMorseNearFarLogBound
import AggarwalHuang.DysonBandPhaseCriticalEndpoint

/-! # A source-controlled scaled far/far pole pair has a factorized logarithmic bound -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem far_far_log_square_le_factorized {P q r L : ℝ}
    (hP : 2 ≤ P) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hLog : |L| ≤ 2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+r)) :
    1+L^2 ≤ (dysonNearFarLogConstant P*(1+q)*(1+r))^2 := by
  have hC := (dysonNearFarLogConstant_bounds hP).1
  have hLinear : 1+|L| ≤ dysonNearFarLogConstant P+11*(q+r) := by
    unfold dysonNearFarLogConstant
    linarith only [hLog]
  have hProduct := nearFar_linear_log_bound_le_factorized hC hq hr (le_rfl : (0:ℝ) ≤ 0)
  simp only [add_zero,mul_one] at hProduct
  have hFactor := hLinear.trans hProduct
  have hc0 : 0 ≤ dysonNearFarLogConstant P := by linarith only [hC]
  have hNonneg : 0 ≤ dysonNearFarLogConstant P*(1+q)*(1+r) := by positivity
  have hSq := (sq_le_sq₀ (by positivity : 0 ≤ 1+|L|) hNonneg).mpr hFactor
  nlinarith only [hSq,sq_abs L,abs_nonneg L]

section
variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
include ht hv₁ hv₂ hMass₁ hMass₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift

set_option maxHeartbeats 800000 in
theorem dyson_far_far_scaled_pair_uniform_log_bound {q r : ℝ}
    (hFarQ : 100*(P^2)⁻¹ ≤ q) (hFarR : 100*(P^2)⁻¹ ≤ r) {w z : ℂ}
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q:ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r:ℂ))
    (hwHeight : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hzHeight : Real.sqrt t/8*Real.exp (-4*r) ≤ z.im) :
    dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius r*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) w)⁻¹‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖w-z‖^2 ≤
      (8*dysonNearFarLogConstant P*(1+q)*(1+r))^2 := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hq : 0 < q := lt_of_lt_of_le (by positivity : 0 < 100*(P^2)⁻¹) hFarQ
  have hr : 0 < r := lt_of_lt_of_le (by positivity : 0 < 100*(P^2)⁻¹) hFarR
  have hw : 0 < w.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*q)).trans_le hwHeight
  have hz : 0 < z.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*r)).trans_le hzHeight
  have hCut : (P^2)⁻¹ ≤ q+r := by linarith only [hFarQ,hFarR,hε]
  have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+(((-1)*q:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hW
  have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)-(((-1)*r:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ
  obtain ⟨hGap₁,hGap₂⟩ := dyson_mixed_steep_commonCap_sum_phase_gap x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hq.le hr.le hCut (by norm_num : |(-1:ℝ)|=1) hW' hZ'
  have hPair := dyson_mixed_steep_pole_pair_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hq hr hw hz hBand₁ hBand₂ hW hZ
    (by linarith only [hGap₁,hr]) (by rw [norm_sub_rev];linarith only [hGap₂,hq])
  let L := Real.log (‖w-star z‖/‖w-z‖)
  let B := 1+L^2
  let K := ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) w)⁻¹‖*
    ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖w-z‖^2
  have hPair' : K ≤ 64*(1+q⁻¹)*(1+r⁻¹)*B := by simpa only [K,B,L,Complex.star_def] using hPair
  have hSq : 0 ≤ dysonBandPhaseInverseRadius q := (dysonBandPhaseInverseRadius_pos hq).le
  have hSr : 0 ≤ dysonBandPhaseInverseRadius r := (dysonBandPhaseInverseRadius_pos hr).le
  have hScaled := mul_le_mul_of_nonneg_left hPair' (mul_nonneg hSq hSr)
  have hWeights := mul_le_mul (dysonBandPhaseInverseRadius_mul_weight_le_one hq)
    (dysonBandPhaseInverseRadius_mul_weight_le_one hr)
    (by positivity : 0 ≤ dysonBandPhaseInverseRadius r*(1+r⁻¹)) (by norm_num : (0:ℝ) ≤ 1)
  have hWB := mul_le_mul_of_nonneg_right hWeights (by dsimp only [B];positivity : 0 ≤ 64*B)
  have hScaledBound : dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius r*K ≤ 64*B := by
    nlinarith only [hScaled,hWB]
  have hLog := (dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hq.le hr.le hCut (by norm_num : |(-1:ℝ)|=1)
    hW' hZ' hwHeight hzHeight).2.2
  have hSquare := far_far_log_square_le_factorized hP hq.le hr.le hLog
  have hFinal := hScaledBound.trans (mul_le_mul_of_nonneg_left hSquare (by norm_num : (0:ℝ) ≤ 64))
  dsimp only [K,B] at hFinal
  convert hFinal using 1 <;> ring

theorem dyson_global_far_far_scaled_pair_uniform_log_bound
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ r,0 < (Z r).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (q r : Ioi (0:ℝ)) (hFarQ : 100*(P^2)⁻¹ ≤ q.val) (hFarR : 100*(P^2)⁻¹ ≤ r.val) :
    dysonBandPhaseInverseRadius q.val*dysonBandPhaseInverseRadius r.val*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) (W q))⁻¹‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (Z r))⁻¹‖/‖W q-Z r‖^2 ≤
      (8*dysonNearFarLogConstant P*(1+q.val)*(1+r.val))^2 := by
  have hBW : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := hBand₁.trans_lt (by norm_num)
  have hBZ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2 := hBand₂.trans_lt (by norm_num)
  have hHW := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁ hBW
    (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) W hWU (fun q => by rw [hWP];push_cast;ring) q
  have hHZ := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₂ hMass₂ k₂ hBZ
    (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) Z hZU (fun r => by simpa only [Complex.ofReal_one,mul_one] using hZP r) r
  apply dyson_far_far_scaled_pair_uniform_log_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hFarQ hFarR (hWP q) (hZP r)
  · have hE : 0 ≤ Real.sqrt t*Real.exp (-4*q.val) := by positivity
    nlinarith only [hHW,hE]
  · have hE : 0 ≤ Real.sqrt t*Real.exp (-4*r.val) := by positivity
    nlinarith only [hHZ,hE]

end
end
end AggarwalHuang
