import AggarwalHuang.SimplePoleBoxIntegral

/-! # Three triangle lengths reduce a triple pole to single poles -/
namespace AggarwalHuang
noncomputable section

theorem inv_triangle_product_le_max_sq_inv_sum {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a ≤ b+c) (hbac : b ≤ a+c) (hcab : c ≤ a+b) :
    (a*b*c)⁻¹ ≤ (max a (max b c))⁻¹^2*(a⁻¹+b⁻¹+c⁻¹) := by
  by_cases ha₀ : a=0
  · simp only [ha₀,zero_mul,inv_zero,zero_add]
    positivity
  by_cases hb₀ : b=0
  · simp only [hb₀,mul_zero,zero_mul,inv_zero,add_zero]
    positivity
  by_cases hc₀ : c=0
  · simp only [hc₀,mul_zero,inv_zero,add_zero]
    positivity
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha₀)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb₀)
  have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc₀)
  have hA : a^2 ≤ a*b+a*c+b*c := by
    have h := mul_le_mul_of_nonneg_left habc ha
    nlinarith only [h,mul_nonneg hb hc]
  have hB : b^2 ≤ a*b+a*c+b*c := by
    have h := mul_le_mul_of_nonneg_left hbac hb
    nlinarith only [h,mul_nonneg ha hc]
  have hC : c^2 ≤ a*b+a*c+b*c := by
    have h := mul_le_mul_of_nonneg_left hcab hc
    nlinarith only [h,mul_nonneg ha hb]
  have hMax : (max a (max b c))^2 ≤ a*b+a*c+b*c := by
    by_cases hab : a ≤ max b c
    · rw [max_eq_right hab]
      by_cases hbc : b ≤ c
      · rw [max_eq_right hbc];exact hC
      · rw [max_eq_left (le_of_not_ge hbc)];exact hB
    · rw [max_eq_left (le_of_not_ge hab)];exact hA
  have hMaxPos : 0 < max a (max b c) := ha'.trans_le (le_max_left _ _)
  have hProd : 0 < a*b*c := by positivity
  have hEq : (max a (max b c))⁻¹^2*(a⁻¹+b⁻¹+c⁻¹)=
      (a⁻¹+b⁻¹+c⁻¹)/(max a (max b c))^2 := by rw [inv_pow];ring
  rw [hEq]
  apply (le_div_iff₀ (sq_pos_of_pos hMaxPos)).mpr
  have hDivide := (div_le_div_of_nonneg_right hMax hProd.le)
  convert hDivide using 1 <;> field_simp [ha₀,hb₀,hc₀]
  ring

end
end AggarwalHuang
