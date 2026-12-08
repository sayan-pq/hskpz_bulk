import AggarwalHuang.InverseHeightLinearization

/-!
# Coefficient bounds for the inverse-height linearization
-/

namespace AggarwalHuang

noncomputable section

theorem abs_inverse_le_of_abs_lower {u ε : ℝ} (hε : 0 < ε) (hu : ε ≤ |u|) : |u⁻¹| ≤ ε⁻¹ := by
  rw [abs_inv]
  exact inv_anti₀ hε hu

theorem inverseHeightLinearizedDiffusion_bounds {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {ε : ℝ}
    (hε : 0 < ε) (hFy : ε ≤ |inverseHeightPartialY F p|) :
    0 ≤ inverseHeightLinearizedDiffusion F p ∧
      inverseHeightLinearizedDiffusion F p ≤ Real.pi^2*ε⁻¹^4 := by
  refine ⟨by unfold inverseHeightLinearizedDiffusion; positivity,?_⟩
  unfold inverseHeightLinearizedDiffusion
  rw [← (show Even 4 by decide).pow_abs (inverseHeightPartialY F p)⁻¹]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_inverse_le_of_abs_lower hε hFy) 4) (sq_nonneg _)

theorem inverseHeightLinearizedDrift_bound {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {ε B : ℝ}
    (hε : 0 < ε) (hFy : ε ≤ |inverseHeightPartialY F p|)
    (hGy : ε ≤ |inverseHeightPartialY G p|) (hGyy : |inverseHeightSecondY G p| ≤ B) :
    |inverseHeightLinearizedDrift F G p| ≤ 4*Real.pi^2*B*ε⁻¹^5 := by
  let u := (inverseHeightPartialY F p)⁻¹
  let v := (inverseHeightPartialY G p)⁻¹
  let r := ε⁻¹
  have hr : 0 ≤ r := (inv_pos.mpr hε).le
  have hu : |u| ≤ r := abs_inverse_le_of_abs_lower hε hFy
  have hv : |v| ≤ r := abs_inverse_le_of_abs_lower hε hGy
  have hB : 0 ≤ B := (abs_nonneg _).trans hGyy
  have hTerm (i j : ℕ) (hij : i+j = 5) : |u^i*v^j| ≤ r^5 := by
    rw [abs_mul,abs_pow,abs_pow,← hij,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu i)
      (pow_le_pow_left₀ (abs_nonneg _) hv j) (pow_nonneg (abs_nonneg _) _) (pow_nonneg hr _)
  have h₁ : |u*v^4| ≤ r^5 := by simpa only [pow_one] using hTerm 1 4 rfl
  have h₂ := hTerm 2 3 rfl
  have h₃ := hTerm 3 2 rfl
  have h₄ : |u^4*v| ≤ r^5 := by simpa only [pow_one] using hTerm 4 1 rfl
  have hSum : |u*v^4+u^2*v^3+u^3*v^2+u^4*v| ≤ 4*r^5 := by
    have h := (abs_add_le (u*v^4+u^2*v^3+u^3*v^2) (u^4*v)).trans
      (add_le_add_left ((abs_add_le (u*v^4+u^2*v^3) (u^3*v^2)).trans
        (add_le_add_left (abs_add_le (u*v^4) (u^2*v^3)) _)) _)
    linarith only [h,h₁,h₂,h₃,h₄]
  unfold inverseHeightLinearizedDrift
  dsimp only
  rw [abs_mul,abs_mul,abs_neg,abs_pow,abs_of_pos Real.pi_pos]
  change Real.pi^2*|inverseHeightSecondY G p| * |u*v^4+u^2*v^3+u^3*v^2+u^4*v| ≤ _
  calc
    _ ≤ Real.pi^2*B*(4*r^5) := mul_le_mul
      (mul_le_mul_of_nonneg_left hGyy (sq_nonneg _)) hSum (abs_nonneg _) (by positivity)
    _ = _ := by dsimp only [r]; ring

end

end AggarwalHuang
