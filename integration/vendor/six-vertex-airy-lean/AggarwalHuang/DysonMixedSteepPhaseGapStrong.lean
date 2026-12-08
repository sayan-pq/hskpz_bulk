import AggarwalHuang.DysonMixedSteepSourceRadius

/-!
# Full summed phase gaps for two source-controlled steep contours

The lower bound retains the sum of the two phase distances. This
supplies a fixed local Morse disk whenever the opposite point lies
beyond the local phase interval.
-/

namespace AggarwalHuang

open Complex

noncomputable section

theorem dyson_mixed_steep_commonCap_sum_phase_gap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r σ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hCut : (P^2)⁻¹ ≤ q+r) (hσ : |σ|=1) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+((σ*q:ℝ):ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-((σ*r:ℝ):ℂ)) :
    (q+r)/2 ≤ ‖finiteDysonPhase t a x w-finiteDysonPhase t a x z‖ ∧
      (q+r)/2 ≤ ‖finiteDysonPhase t b x w-finiteDysonPhase t b x z‖ := by
  let B := dysonMixedSourceRadius x ht a b A
  have hB := dysonMixedSourceRadius_bounds x ht (a := a) (b := b) hA
  have hRadius : B ≤ 256*P^3 := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂
    hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP3 : P^3 ≤ P^6 := by
    have h := le_mul_of_one_le_right (pow_nonneg hP0.le 3) (one_le_pow₀ hP : 1 ≤ P^3)
    convert h using 1
    ring
  have hBCap : B ≤ 768*P^6 := by nlinarith only [hRadius,hP3,pow_nonneg hP0.le 6]
  have hε := inverse_square_phase_cutoff_mem hP
  have hShiftOne : |a-b| ≤ 1 := hShift.trans
    ((inv_le_one₀ (by positivity : 0 < 10000*P^10)).mpr (by
      have hP10 : 1 ≤ P^10 := one_le_pow₀ hP
      linarith only [hP10]))
  have hSmall : |a-b| * P*(3+2*B) ≤ (P^2)⁻¹/4 :=
    polynomial_mixed_phase_smallness hP hB.1 hBCap hShift
  obtain ⟨hw,hz⟩ := norm_mixed_steep_pair_le_source_radius x ht hA hX hq hr hσ hW hZ
  have hGapA := dyson_mixed_steep_phase_gap x ht hP hN hInv hShiftOne hB.1 hB.2.1 hB.2.2
    hε.1 hε.2 hCut hSmall hσ hz hW hZ
  have hW' : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(((-σ)*r:ℝ):ℂ) := by
    rw [hZ]
    push_cast
    ring
  have hZ' : finiteDysonPhase t a x w=dysonCriticalPhase x ht a-(((-σ)*q:ℝ):ℂ) := by
    rw [hW]
    push_cast
    ring
  have hGapB := dyson_mixed_steep_phase_gap x ht hP hN hInv
    (by simpa only [abs_sub_comm] using hShiftOne) hB.1 hB.2.2 hB.2.1
    hε.1 hε.2 (by simpa only [add_comm] using hCut)
    (by simpa only [abs_sub_comm] using hSmall) (by simpa only [abs_neg] using hσ)
    (by simpa only [add_comm] using hw) hW' hZ'
  refine ⟨hGapA,?_⟩
  simpa only [add_comm,norm_sub_rev] using hGapB

end
end AggarwalHuang
