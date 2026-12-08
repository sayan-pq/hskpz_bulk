import AggarwalHuang.DysonFarFarScaledPairLogBound

/-! # A logarithmic pole-pair bound for every positive pair above the sum cutoff -/
namespace AggarwalHuang
open Complex Set
noncomputable section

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
theorem dyson_positive_sum_cut_scaled_pair_uniform_log_bound {q r : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hCut : (P^2)⁻¹ ≤ q+r) {w z : ℂ}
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
  have hw : 0 < w.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*q)).trans_le hwHeight
  have hz : 0 < z.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*r)).trans_le hzHeight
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

end
end
end AggarwalHuang
