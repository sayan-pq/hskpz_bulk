import AggarwalHuang.TallRectangleHolderScales

/-!
# The inner aspect used for a fixed target rank in Section 14.4
-/

namespace AggarwalHuang

noncomputable section

/-- Solve exactly for the aspect whose retained rank is `i`. -/
def tallDensityAuxiliaryAspect (k i : ℕ) (ζ : ℝ) : ℝ :=
  ((i:ℝ)/(k:ℝ))^(2/(3*ζ):ℝ)

theorem tallDensityAuxiliaryAspect_retained_count {k i : ℕ} (hk : 0 < k)
    {ζ : ℝ} (hζ : 0 < ζ) :
    (tallDensityAuxiliaryAspect k i ζ)^(3*ζ/2:ℝ)*(k:ℝ) = i := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold tallDensityAuxiliaryAspect
  rw [← Real.rpow_mul (by positivity),show (2/(3*ζ))*(3*ζ/2)=1 by field_simp,
    Real.rpow_one,div_mul_cancel₀ _ hK.ne']

theorem tallDensityAuxiliaryAspect_le {k i : ℕ} (hk : 0 < k)
    {ζ V : ℝ} (hζ : 0 < ζ) (hV : 1 ≤ V)
    (hi : (i:ℝ) ≤ V^(3*ζ/2:ℝ)*(k:ℝ)) :
    tallDensityAuxiliaryAspect k i ζ ≤ V := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have h := Real.rpow_le_rpow (show 0 ≤ (i:ℝ)/(k:ℝ) by positivity) ((div_le_iff₀ hK).mpr hi)
    (show 0 ≤ 2/(3*ζ) by positivity)
  unfold tallDensityAuxiliaryAspect
  apply h.trans_eq
  rw [← Real.rpow_mul (zero_le_one.trans hV),show (3*ζ/2)*(2/(3*ζ))=1 by field_simp,Real.rpow_one]

theorem tallDensityAuxiliaryAspect_lower {k i : ℕ} (hk : 0 < k)
    {ζ L S : ℝ} (hζ : 0 < ζ) (hL : 1 ≤ L)
    (hi : L^(6*S*tallRectangleChi:ℝ)*(k:ℝ) ≤ (i:ℝ)) :
    L^(4*S*tallRectangleChi/ζ:ℝ) ≤ tallDensityAuxiliaryAspect k i ζ := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) (6*S*tallRectangleChi))
    ((le_div_iff₀ hK).mpr hi) (show 0 ≤ 2/(3*ζ) by positivity)
  rw [← Real.rpow_mul (zero_le_one.trans hL),
    show (6*S*tallRectangleChi)*(2/(3*ζ))=4*S*tallRectangleChi/ζ by field_simp; ring] at h
  exact h

theorem tallDensityAuxiliaryAspect_full_count_gt {k i : ℕ} (hk : 0 < k) (hi : k < i)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    (i:ℝ) < (tallDensityAuxiliaryAspect k i ζ)^(3/2:ℝ)*(k:ℝ) := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hI : 1 < (i:ℝ)/(k:ℝ) := (lt_div_iff₀ hK).mpr (by rw [one_mul]; exact_mod_cast hi)
  have hExp : 1 < (2/(3*ζ))*(3/2) := by
    rw [show (2/(3*ζ))*(3/2)=(1:ℝ)/ζ by field_simp]
    exact (lt_div_iff₀ hζ).mpr (by rwa [one_mul])
  unfold tallDensityAuxiliaryAspect
  rw [← Real.rpow_mul (zero_lt_one.trans hI).le]
  have h := Real.rpow_lt_rpow_of_exponent_lt hI hExp
  rw [Real.rpow_one] at h
  exact (div_mul_cancel₀ _ hK.ne').symm.trans_lt (mul_lt_mul_of_pos_right h hK)

end
end AggarwalHuang
