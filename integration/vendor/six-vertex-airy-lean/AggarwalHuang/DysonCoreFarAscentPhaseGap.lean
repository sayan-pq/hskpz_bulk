import AggarwalHuang.DysonSeparatedAscentPhaseGap

/-! # An ascent core stays separated from a farther ascent tail -/

namespace AggarwalHuang
open Complex
noncomputable section

theorem core_far_ascent_phase_gap_of_error {q r ε : ℝ} (hε : 0 < ε)
    (hq : q ≤ ε) (hr : 100*ε ≤ r) {U V W : ℂ}
    (hId : ((r-q:ℝ):ℂ)=U+V-W)
    (hError : ‖V‖+‖W‖ ≤ ε/4000+(q+r)/4) : r/2 ≤ ‖U‖ := by
  have hNonneg : 0 ≤ r-q := by linarith only [hε,hq,hr]
  have hTri := (norm_sub_le (U+V) W).trans (add_le_add_left (norm_add_le U V) ‖W‖)
  rw [←hId,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hNonneg] at hTri
  linarith only [hTri,hError,hq,hr,hε]

theorem dyson_mixed_ascent_phase_gap_of_core_and_far_tail {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq : 0 ≤ q) (hCore : q ≤ (P^2)⁻¹)
    (hTail : 100*(P^2)⁻¹ ≤ r) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(q:ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(r:ℂ)) :
    r/2 ≤ ‖finiteDysonPhase t a x z-finiteDysonPhase t a x w‖ ∧
      r/2 ≤ ‖finiteDysonPhase t b x z-finiteDysonPhase t b x w‖ := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε := inverse_square_phase_cutoff_mem hP1
  have hr : 0 ≤ r := by linarith only [hε.1,hTail]
  let B := dysonMixedSourceRadius x ht a b A
  have hB := dysonMixedSourceRadius_bounds x ht (a:=a) (b:=b) hA
  have hRadius := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP1 hN hT hInv hA hAP hX ha hb
  have hP3 : P^3 ≤ P^6 := pow_le_pow_right₀ hP1 (by norm_num)
  have hBCap : B ≤ 768*P^6 := by nlinarith only [hRadius,hP3,pow_nonneg hP0.le 6]
  have hSmall : |a-b| * P*(3+2*B) ≤ (P^2)⁻¹/4000 := by
    have h := polynomial_mixed_phase_smallness_thousandth hP hB.1 hBCap hShift
    linarith only [h]
  have hShiftOne : |a-b| ≤ 1 := hShift.trans (inv_le_one_of_one_le₀ (by
    have h := one_le_pow₀ hP1 (n:=10)
    nlinarith only [h]))
  have hδP : |a-b| * P ≤ 1/4 := by
    have hNonneg : 0 ≤ |a-b| * P := mul_nonneg (abs_nonneg _) hP0.le
    have hB1 : 1 ≤ B := hB.1
    nlinarith only [hSmall,hB1,hNonneg,hε.2]
  have hw₀ := norm_steep_point_le_source_radius (σ:=1) x ht hA hX hq (by norm_num)
    (by simpa only [one_mul] using hW)
  have hz₀ := norm_steep_point_le_source_radius (σ:=1) x ht hA hX hr (by norm_num)
    (by simpa only [one_mul] using hZ)
  have hBa : dysonPhasePairRadiusBase (m+1) t a A (dysonCriticalPhase x ht a) ≤ B := le_max_left _ _
  have hBb : dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b) ≤ B := le_max_right _ _
  have hw : ‖w‖ ≤ B+(q+r) := by linarith only [hw₀,hBa,hr]
  have hz : ‖z‖ ≤ B+(q+r) := by linarith only [hz₀,hBb,hq]
  have hErr (y : ℂ) (hy : ‖y‖ ≤ B+(q+r)) :
      ‖dysonCriticalPhase x ht a-dysonCriticalPhase x ht b‖+
        ‖finiteDysonPhase t a x y-finiteDysonPhase t b x y‖ ≤ (P^2)⁻¹/4000+(q+r)/4 := by
    have h := dyson_mixed_observation_phase_error_le x ht hP1 hN hInv hShiftOne hB.2.1 hB.2.2 hy
    have hMul := mul_le_mul_of_nonneg_right hδP (add_nonneg hq hr)
    nlinarith only [h,hSmall,hMul]
  constructor
  · apply core_far_ascent_phase_gap_of_error hε.1 hCore hTail
      (V:=dysonCriticalPhase x ht a-dysonCriticalPhase x ht b)
      (W:=finiteDysonPhase t a x z-finiteDysonPhase t b x z)
    · rw [hW,hZ];push_cast;ring
    · exact hErr z hz
  · apply core_far_ascent_phase_gap_of_error hε.1 hCore hTail
      (V:=dysonCriticalPhase x ht a-dysonCriticalPhase x ht b)
      (W:=finiteDysonPhase t a x w-finiteDysonPhase t b x w)
    · rw [hW,hZ];push_cast;ring
    · exact hErr w hw

end
end AggarwalHuang
