import AggarwalHuang.DysonMixedPhaseLogDistance

/-! # Explicit polynomial choices for the mixed-observation phase gap -/

namespace AggarwalHuang

noncomputable section

theorem polynomial_mixed_phase_smallness {P B δ : ℝ}
    (hP : 1 ≤ P) (hB : 1 ≤ B) (hBcap : B ≤ 768*P^6)
    (hδ : δ ≤ (10000*P^10)⁻¹) :
    δ*P*(3+2*B) ≤ (P^2)⁻¹/4 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP6 : 1 ≤ P^6 := one_le_pow₀ hP
  have hRadius : 3+2*B ≤ 1539*P^6 := by nlinarith only [hBcap,hP6]
  calc
    _ ≤ (10000*P^10)⁻¹*P*(1539*P^6) := by gcongr
    _ = 1539/(10000*P^3) := by field_simp
    _ ≤ (P^2)⁻¹/4 := by
      rw [show (P^2)⁻¹/4=1/(4*P^2) by field_simp]
      apply (div_le_div_iff₀ (by positivity : 0 < 10000*P^3) (by positivity : 0 < 4*P^2)).mpr
      have hScalar : (1539:ℝ)*4 ≤ 10000*P := by linarith only [hP]
      have hMult := mul_le_mul_of_nonneg_right hScalar (sq_nonneg P)
      nlinarith only [hMult]

theorem inverse_square_phase_cutoff_mem {P : ℝ} (hP : 1 ≤ P) :
    0 < (P^2)⁻¹ ∧ (P^2)⁻¹ ≤ 1 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  exact ⟨by positivity,(inv_le_one₀ (by positivity)).mpr (one_le_pow₀ hP)⟩

end
end AggarwalHuang
