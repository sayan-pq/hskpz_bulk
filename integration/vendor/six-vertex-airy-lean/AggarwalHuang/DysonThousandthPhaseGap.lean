import AggarwalHuang.DysonMixedSteepPhaseGapStrong

/-! # A smaller phase cutoff retains the actual mixed-observation phase gaps -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem polynomial_mixed_phase_smallness_thousandth {P B δ : ℝ}
    (hP : 1000000 ≤ P) (hB : 1 ≤ B) (hBcap : B ≤ 768*P^6)
    (hδ : δ ≤ (10000*P^10)⁻¹) :
    δ*P*(3+2*B) ≤ (P^2)⁻¹/1000/4 := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hP6 : 1 ≤ P^6 := one_le_pow₀ hP1
  have hRadius : 3+2*B ≤ 1539*P^6 := by nlinarith only [hBcap,hP6]
  calc
    _ ≤ (10000*P^10)⁻¹*P*(1539*P^6) := by gcongr
    _ = 1539/(10000*P^3) := by field_simp
    _ ≤ (P^2)⁻¹/1000/4 := by
      rw [show (P^2)⁻¹/1000/4=1/(4000*P^2) by field_simp;norm_num]
      apply (div_le_div_iff₀ (by positivity : 0 < 10000*P^3) (by positivity : 0 < 4000*P^2)).mpr
      have hScalar : (1539:ℝ)*4000 ≤ 10000*P := by linarith only [hP]
      have hMult := mul_le_mul_of_nonneg_right hScalar (sq_nonneg P)
      nlinarith only [hMult]

theorem dyson_mixed_steep_sum_phase_gap_thousandth {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r σ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hCut : ((P^2)⁻¹/1000) ≤ q+r) (hσ : |σ|=1) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+((σ*q:ℝ):ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-((σ*r:ℝ):ℂ)) :
    (q+r)/2 ≤ ‖finiteDysonPhase t a x w-finiteDysonPhase t a x z‖ ∧
      (q+r)/2 ≤ ‖finiteDysonPhase t b x w-finiteDysonPhase t b x z‖ := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  let B := dysonMixedSourceRadius x ht a b A
  have hB := dysonMixedSourceRadius_bounds x ht (a := a) (b := b) hA
  have hRadius : B ≤ 256*P^3 := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂
    hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hT hInv hA hAP hX ha hb
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hP3 : P^3 ≤ P^6 := by
    have h := le_mul_of_one_le_right (pow_nonneg hP0.le 3) (one_le_pow₀ hP1 : 1 ≤ P^3)
    convert h using 1
    ring
  have hBCap : B ≤ 768*P^6 := by nlinarith only [hRadius,hP3,pow_nonneg hP0.le 6]
  have hεBase := inverse_square_phase_cutoff_mem hP1
  have hε : 0 < (P^2)⁻¹/1000 ∧ (P^2)⁻¹/1000 ≤ 1 :=
    ⟨div_pos hεBase.1 (by norm_num),(div_le_self hεBase.1.le (by norm_num : (1:ℝ) ≤ 1000)).trans hεBase.2⟩
  have hShiftOne : |a-b| ≤ 1 := hShift.trans
    ((inv_le_one₀ (by positivity : 0 < 10000*P^10)).mpr (by
      have hP10 : 1 ≤ P^10 := one_le_pow₀ hP1
      linarith only [hP10]))
  have hSmall : |a-b| * P*(3+2*B) ≤ ((P^2)⁻¹/1000)/4 :=
    polynomial_mixed_phase_smallness_thousandth hP hB.1 hBCap hShift
  obtain ⟨hw,hz⟩ := norm_mixed_steep_pair_le_source_radius x ht hA hX hq hr hσ hW hZ
  have hGapA := dyson_mixed_steep_phase_gap x ht hP1 hN hInv hShiftOne hB.1 hB.2.1 hB.2.2
    hε.1 hε.2 hCut hSmall hσ hz hW hZ
  have hW' : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(((-σ)*r:ℝ):ℂ) := by
    rw [hZ]
    push_cast
    ring
  have hZ' : finiteDysonPhase t a x w=dysonCriticalPhase x ht a-(((-σ)*q:ℝ):ℂ) := by
    rw [hW]
    push_cast
    ring
  have hGapB := dyson_mixed_steep_phase_gap x ht hP1 hN hInv
    (by simpa only [abs_sub_comm] using hShiftOne) hB.1 hB.2.2 hB.2.1
    hε.1 hε.2 (by simpa only [add_comm] using hCut)
    (by simpa only [abs_sub_comm] using hSmall) (by simpa only [abs_neg] using hσ)
    (by simpa only [add_comm] using hw) hW' hZ'
  refine ⟨hGapA,?_⟩
  simpa only [add_comm,norm_sub_rev] using hGapB


end
end AggarwalHuang
