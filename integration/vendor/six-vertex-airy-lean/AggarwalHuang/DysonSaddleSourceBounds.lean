import AggarwalHuang.DysonMidquantileHeightBound

/-!
# General finite-source saddle coordinates from the actual mass equation

At least one source lies within the square-root total time scale of
the saddle. A bound on the source support therefore controls the full
complex saddle, and a common polynomial cap gives a linear bound.
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem exists_source_norm_sub_dysonSaddle_le_sqrt_count_time {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) :
    ∃ i : Fin (m+1),‖(u:ℂ)+(v:ℂ)*I-(x i:ℂ)‖ ≤ Real.sqrt (criticalCount m*t) := by
  let N := criticalCount m
  let D := fun i : Fin (m+1) => dysonDistanceSq (u-x i) v
  have hN : 0 < N := criticalCount_pos m
  have hD (i : Fin (m+1)) : 0 < D i :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hConst : (∑ _i : Fin (m+1),(N*t)⁻¹)=t⁻¹ := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hCast : ((m+1:ℕ):ℝ)=N := by simp only [N,criticalCount,Nat.cast_add,Nat.cast_one]
    rw [hCast]
    rw [mul_inv,←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
  have hSum : (∑ _i : Fin (m+1),(N*t)⁻¹) ≤ ∑ i : Fin (m+1),(D i)⁻¹ := by
    rw [hConst]
    exact hMass.ge
  obtain ⟨i,-,hi⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty : (Finset.univ : Finset (Fin (m+1))).Nonempty) hSum
  have hDist : D i ≤ N*t := (inv_le_inv₀ (mul_pos hN ht) (hD i)).mp hi
  have hNorm : ‖(u:ℂ)+(v:ℂ)*I-(x i:ℂ)‖^2=D i := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [D,dysonDistanceSq,pow_two]
  refine ⟨i,?_⟩
  rw [←Real.sqrt_sq (norm_nonneg ((u:ℂ)+(v:ℂ)*I-(x i:ℂ))),hNorm]
  exact Real.sqrt_le_sqrt hDist

theorem norm_dysonSaddle_le_source_add_sqrt_count_time {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hx : ∀ i,|x i| ≤ A) :
    ‖(u:ℂ)+(v:ℂ)*I‖ ≤ A+Real.sqrt (criticalCount m*t) := by
  obtain ⟨i,hi⟩ := exists_source_norm_sub_dysonSaddle_le_sqrt_count_time x ht hv hMass
  have h := norm_add_le ((u:ℂ)+(v:ℂ)*I-(x i:ℂ)) (x i:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,hi,hx i]

theorem norm_dysonSaddle_le_two_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hx : ∀ i,|x i| ≤ A)
    (hP : 0 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hA : A ≤ P) :
    ‖(u:ℂ)+(v:ℂ)*I‖ ≤ 2*P := by
  have hProduct : criticalCount m*t ≤ P^2 := by
    simpa only [pow_two] using mul_le_mul hN hT ht.le hP
  have hSqrt : Real.sqrt (criticalCount m*t) ≤ P := Real.sqrt_le_iff.mpr ⟨hP,hProduct⟩
  exact (norm_dysonSaddle_le_source_add_sqrt_count_time x ht hv hMass hx).trans (by linarith only [hA,hSqrt])

end
end AggarwalHuang
