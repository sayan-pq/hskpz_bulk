import AggarwalHuang.DysonHalfPhaseGradientDefect

/-!
# The mass equation is subcritical beyond the source support
-/

namespace AggarwalHuang

open Set

noncomputable section

theorem dysonHeightMass_le_count_div_horizontal_gap_sq {n : ℕ}
    (x : Fin n → ℝ) {U R : ℝ} (hR : 0 < R) (hGap : ∀ i,R ≤ |U-x i|) (b : ℝ) :
    dysonHeightMass x U b ≤ (n:ℝ)/R^2 := by
  have hRSq : 0 < R^2 := sq_pos_of_pos hR
  have hEach (i : Fin n) : (dysonDistanceSq (U-x i) b)⁻¹ ≤ (R^2)⁻¹ := by
    have hSq : R^2 ≤ (U-x i)^2 := by
      have h := sq_le_sq₀ hR.le (abs_nonneg (U-x i)) |>.mpr (hGap i)
      simpa only [sq_abs] using h
    have hDen : R^2 ≤ dysonDistanceSq (U-x i) b := by
      dsimp only [dysonDistanceSq]
      nlinarith only [hSq,sq_nonneg b]
    exact (inv_le_inv₀ (hRSq.trans_le hDen) hRSq).mpr hDen
  calc
    _ ≤ ∑ _i : Fin n,(R^2)⁻¹ := Finset.sum_le_sum fun i _ => hEach i
    _ = (n:ℝ)/R^2 := by simp [div_eq_mul_inv]

theorem dysonHeightMass_le_inv_time_of_horizontal_gap {n : ℕ}
    (x : Fin n → ℝ) {t U R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hGap : ∀ i,R ≤ |U-x i|) (hSquare : (n:ℝ)*t ≤ R^2) (b : ℝ) :
    dysonHeightMass x U b ≤ t⁻¹ := by
  apply (dysonHeightMass_le_count_div_horizontal_gap_sq x hR hGap b).trans
  rw [inv_eq_one_div]
  exact (div_le_div_iff₀ (sq_pos_of_pos hR) ht).mpr (by simpa only [one_mul] using hSquare)

theorem dysonHeightMass_le_inv_time_far_source {n : ℕ}
    (x : Fin n → ℝ) {t U A : ℝ} (ht : 0 < t) (hSource : ∀ i,|x i| ≤ A)
    (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|) (b : ℝ) :
    dysonHeightMass x U b ≤ t⁻¹ := by
  let R := Real.sqrt ((n:ℝ)*t)+1
  have hR : 0 < R := by dsimp only [R];positivity
  have hGap (i : Fin n) : R ≤ |U-x i| := by
    have hTri : |U| ≤ |U-x i|+|x i| := by
      simpa only [sub_add_cancel] using abs_add_le (U-x i) (x i)
    dsimp only [R]
    linarith only [hFar,hTri,hSource i]
  apply dysonHeightMass_le_inv_time_of_horizontal_gap x ht hR hGap _ b
  have hSq := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) ht.le)
  have hSqrt := Real.sqrt_nonneg ((n:ℝ)*t)
  dsimp only [R]
  nlinarith only [hSq,hSqrt]

end

end AggarwalHuang
