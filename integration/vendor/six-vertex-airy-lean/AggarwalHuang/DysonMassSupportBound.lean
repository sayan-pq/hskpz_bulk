import AggarwalHuang.DysonSaddleSourceBounds

/-!
# A source support bound throughout the supercritical mass region

Whenever the height mass is at least the inverse time, one source lies
within the square-root total time distance. This bounds the full complex
coordinate throughout that region, including every lower descent sheet.
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem exists_source_distance_le_sqrt_count_time_of_mass_ge {m : ℕ}
    (x : Fin (m+1) → ℝ) {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 < w.im)
    (hMass : t⁻¹ ≤ dysonHeightMass x w.re w.im) :
    ∃ i : Fin (m+1),‖w-(x i:ℂ)‖ ≤ Real.sqrt (criticalCount m*t) := by
  let N := criticalCount m
  let D := fun i : Fin (m+1) => dysonDistanceSq (w.re-x i) w.im
  have hN : 0 < N := criticalCount_pos m
  have hD (i : Fin (m+1)) : 0 < D i :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
  have hConst : (∑ _i : Fin (m+1),(N*t)⁻¹)=t⁻¹ := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hCast : ((m+1:ℕ):ℝ)=N := by simp only [N,criticalCount,Nat.cast_add,Nat.cast_one]
    rw [hCast,mul_inv,←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
  have hSum : (∑ _i : Fin (m+1),(N*t)⁻¹) ≤ ∑ i : Fin (m+1),(D i)⁻¹ := by
    rw [hConst]
    exact hMass
  obtain ⟨i,-,hi⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (m+1))).Nonempty) hSum
  have hDist : D i ≤ N*t := (inv_le_inv₀ (mul_pos hN ht) (hD i)).mp hi
  have hNorm : ‖w-(x i:ℂ)‖^2=D i := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      sub_zero,D,dysonDistanceSq]
    ring
  refine ⟨i,?_⟩
  rw [←Real.sqrt_sq (norm_nonneg (w-(x i:ℂ))),hNorm]
  exact Real.sqrt_le_sqrt hDist

theorem norm_le_source_add_sqrt_count_time_of_mass_ge {m : ℕ}
    (x : Fin (m+1) → ℝ) {t A : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 < w.im)
    (hMass : t⁻¹ ≤ dysonHeightMass x w.re w.im) (hx : ∀ i,|x i| ≤ A) :
    ‖w‖ ≤ A+Real.sqrt (criticalCount m*t) := by
  obtain ⟨i,hi⟩ := exists_source_distance_le_sqrt_count_time_of_mass_ge x ht hw hMass
  have h := norm_add_le (w-(x i:ℂ)) (x i:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,hi,hx i]

end
end AggarwalHuang
