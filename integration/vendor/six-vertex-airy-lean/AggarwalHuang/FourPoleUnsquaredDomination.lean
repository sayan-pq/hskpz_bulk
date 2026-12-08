import AggarwalHuang.FourPolePairDomination

/-!
# A cycle bound retaining only unsquared pole pairs

The triangle inequalities around the four-point cycle control its
largest pole. This avoids introducing artificial squared poles at
individual contour crossings in the critical core.
-/

namespace AggarwalHuang

open Complex

noncomputable section

theorem max_four_sq_le_pair_products {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : a ≤ b+c+d) (hB : b ≤ a+c+d) (hC : c ≤ a+b+d) (hD : d ≤ a+b+c) :
    (max (max a b) (max c d))^2 ≤ a*b+a*c+a*d+b*c+b*d+c*d := by
  have hRA := mul_le_mul_of_nonneg_left hA ha
  have hRB := mul_le_mul_of_nonneg_left hB hb
  have hRC := mul_le_mul_of_nonneg_left hC hc
  have hRD := mul_le_mul_of_nonneg_left hD hd
  rcases max_choice (max a b) (max c d) with h | h
  · rw [h]
    rcases max_choice a b with h | h <;> rw [h] <;>
      nlinarith only [hRA,hRB,mul_nonneg ha hc,mul_nonneg ha hd,
        mul_nonneg hb hc,mul_nonneg hb hd,mul_nonneg hc hd]
  · rw [h]
    rcases max_choice c d with h | h <;> rw [h] <;>
      nlinarith only [hRC,hRD,mul_nonneg ha hb,mul_nonneg ha hc,
        mul_nonneg ha hd,mul_nonneg hb hc,mul_nonneg hb hd]

theorem fourCyclePole_le_other_three (w₁ w₂ z₁ z₂ : ℂ) :
    ‖w₁-z₁‖ ≤ ‖w₁-z₂‖+‖w₂-z₁‖+‖w₂-z₂‖ := by
  have h := (dist_triangle w₁ z₂ z₁).trans
    (add_le_add_right (dist_triangle z₂ w₂ z₁) (dist w₁ z₂))
  simp only [dist_eq_norm,norm_sub_rev z₂ w₂] at h
  linarith only [h]

def fourCyclePoleScale (w₁ w₂ z₁ z₂ : ℂ) : ℝ :=
  max (max ‖w₁-z₁‖ ‖w₁-z₂‖) (max ‖w₂-z₁‖ ‖w₂-z₂‖)

def fourCycleUnsquaredPairs (w₁ w₂ z₁ z₂ : ℂ) : ℝ :=
  (‖w₁-z₁‖*‖w₁-z₂‖)⁻¹+(‖w₁-z₁‖*‖w₂-z₁‖)⁻¹+(‖w₁-z₁‖*‖w₂-z₂‖)⁻¹+
    (‖w₁-z₂‖*‖w₂-z₁‖)⁻¹+(‖w₁-z₂‖*‖w₂-z₂‖)⁻¹+(‖w₂-z₁‖*‖w₂-z₂‖)⁻¹

theorem fourCyclePoleScale_sq_le_pair_products (w₁ w₂ z₁ z₂ : ℂ) :
    fourCyclePoleScale w₁ w₂ z₁ z₂^2 ≤
      ‖w₁-z₁‖*‖w₁-z₂‖+‖w₁-z₁‖*‖w₂-z₁‖+‖w₁-z₁‖*‖w₂-z₂‖+
        ‖w₁-z₂‖*‖w₂-z₁‖+‖w₁-z₂‖*‖w₂-z₂‖+‖w₂-z₁‖*‖w₂-z₂‖ := by
  apply max_four_sq_le_pair_products (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  · exact fourCyclePole_le_other_three w₁ w₂ z₁ z₂
  · have h := fourCyclePole_le_other_three w₁ w₂ z₂ z₁
    linarith only [h]
  · have h := fourCyclePole_le_other_three w₂ w₁ z₁ z₂
    linarith only [h]
  · have h := fourCyclePole_le_other_three w₂ w₁ z₂ z₁
    linarith only [h]

theorem four_pole_scalar_unsquared_bound {v a b c d R : ℝ}
    (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hR : R^2 ≤ a*b+a*c+a*d+b*c+b*d+c*d) :
    R^2*(v/(a*b*c*d)) ≤
      v*((a*b)⁻¹+(a*c)⁻¹+(a*d)⁻¹+(b*c)⁻¹+(b*d)⁻¹+(c*d)⁻¹) := by
  have h := mul_le_mul_of_nonneg_left hR hv
  apply (mul_le_mul_iff_left₀ (show 0 < a*b*c*d by positivity)).mp
  field_simp [ha.ne',hb.ne',hc.ne',hd.ne']
  nlinarith only [h]

theorem norm_fourPole_cycle_mul_scale_sq_le_unsquared_pairs
    (a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ : ℂ)
    (h₁₁ : w₁ ≠ z₁) (h₁₂ : w₁ ≠ z₂) (h₂₁ : w₂ ≠ z₁) (h₂₂ : w₂ ≠ z₂) :
    fourCyclePoleScale w₁ w₂ z₁ z₂^2*
      ‖a₁*a₂*b₁*b₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ ≤
        (‖a₁‖*‖a₂‖*‖b₁‖*‖b₂‖)*fourCycleUnsquaredPairs w₁ w₂ z₁ z₂ := by
  simp only [norm_div,norm_mul,fourCycleUnsquaredPairs]
  exact four_pole_scalar_unsquared_bound (by positivity)
    (norm_pos_iff.mpr (sub_ne_zero.mpr h₁₁)) (norm_pos_iff.mpr (sub_ne_zero.mpr h₁₂))
    (norm_pos_iff.mpr (sub_ne_zero.mpr h₂₁)) (norm_pos_iff.mpr (sub_ne_zero.mpr h₂₂))
    (fourCyclePoleScale_sq_le_pair_products w₁ w₂ z₁ z₂)

theorem fourCyclePoleScale_nonneg (w₁ w₂ z₁ z₂ : ℂ) :
    0 ≤ fourCyclePoleScale w₁ w₂ z₁ z₂ :=
  (norm_nonneg (w₁-z₁)).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem norm_fourPole_cycle_le_unsquared_pairs_of_scale_lower
    (a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ : ℂ)
    (h₁₁ : w₁ ≠ z₁) (h₁₂ : w₁ ≠ z₂) (h₂₁ : w₂ ≠ z₁) (h₂₂ : w₂ ≠ z₂)
    {ρ : ℝ} (hρ : 0 < ρ) (hScale : ρ ≤ fourCyclePoleScale w₁ w₂ z₁ z₂) :
    ‖a₁*a₂*b₁*b₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ ≤
      (‖a₁‖*‖a₂‖*‖b₁‖*‖b₂‖)*fourCycleUnsquaredPairs w₁ w₂ z₁ z₂/ρ^2 := by
  have h := norm_fourPole_cycle_mul_scale_sq_le_unsquared_pairs a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂
    h₁₁ h₁₂ h₂₁ h₂₂
  apply (le_div_iff₀ (sq_pos_of_pos hρ)).mpr
  have hSq : ρ^2 ≤ fourCyclePoleScale w₁ w₂ z₁ z₂^2 := by gcongr
  have hMul := mul_le_mul_of_nonneg_right hSq
    (norm_nonneg (a₁*a₂*b₁*b₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))))
  nlinarith only [hMul,h]

theorem norm_sub_centers_le_fourCyclePoleScale
    (s₁ s₂ w₁ w₂ z₁ z₂ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hFirst : ‖w₁-s₁‖ ≤ C*‖w₁-z₂‖) (hSecond : ‖z₁-s₂‖ ≤ C*‖w₂-z₁‖) :
    ‖s₁-s₂‖ ≤ (2*C+1)*fourCyclePoleScale w₁ w₂ z₁ z₂ := by
  let R := fourCyclePoleScale w₁ w₂ z₁ z₂
  have h₁₁ : ‖w₁-z₁‖ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have h₁₂ : ‖w₁-z₂‖ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have h₂₁ : ‖w₂-z₁‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hTri := (dist_triangle s₁ w₁ s₂).trans
    (add_le_add_right (dist_triangle w₁ z₁ s₂) (dist s₁ w₁))
  simp only [dist_eq_norm,norm_sub_rev s₁ w₁] at hTri
  have hA := hFirst.trans (mul_le_mul_of_nonneg_left h₁₂ hC)
  have hB := hSecond.trans (mul_le_mul_of_nonneg_left h₂₁ hC)
  change ‖s₁-s₂‖ ≤ (2*C+1)*R
  nlinarith only [hTri,hA,hB,h₁₁]

end
end AggarwalHuang
