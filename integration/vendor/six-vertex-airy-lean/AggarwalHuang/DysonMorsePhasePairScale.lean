import AggarwalHuang.DysonMorseInversePhasePair

/-! # The fixed local radius and the genuine far inverse-phase radius -/

namespace AggarwalHuang

noncomputable section

theorem dysonBandPhaseInverseRadius_mul_weight_le_one {q : ℝ} (hq : 0 < q) :
    dysonBandPhaseInverseRadius q*(1+q⁻¹) ≤ 1 := by
  by_cases hSmall : q ≤ 1/2
  · rw [dysonBandPhaseInverseRadius,min_eq_left (by linarith only [hSmall])]
    have hEq : (q/2)*(1+q⁻¹)=(q+1)/2 := by field_simp [hq.ne']
    rw [hEq]
    linarith only [hSmall]
  · rw [dysonBandPhaseInverseRadius,min_eq_right (by linarith only [hSmall])]
    have hInv : q⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hq).mpr (by linarith only [hSmall])
    linarith only [hInv]

theorem local_far_pair_scaled_bound_of_weighted_bound {q K B : ℝ}
    (hq : 0 < q) (hB : 0 ≤ B) (hPair : K ≤ 16*(1+q⁻¹)*B) :
    dysonBandPhaseInverseRadius q*K ≤ 16*B := by
  have hS : 0 ≤ dysonBandPhaseInverseRadius q := (dysonBandPhaseInverseRadius_pos hq).le
  have h := mul_le_mul_of_nonneg_left hPair hS
  have hWeight := mul_le_mul_of_nonneg_right
    (dysonBandPhaseInverseRadius_mul_weight_le_one hq) (by positivity : 0 ≤ 16*B)
  nlinarith only [h,hWeight]

end
end AggarwalHuang
