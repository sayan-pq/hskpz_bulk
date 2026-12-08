import AggarwalHuang.DysonSaddleSourceBounds

/-! # A source-only bound on the observation coordinate of an actual saddle -/
namespace AggarwalHuang
open Complex Set
noncomputable section

set_option maxHeartbeats 500000

theorem abs_dysonGraphEdge_le_two_abs_re_add_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (_hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A) :
    |dysonGraphEdge t x u v| ≤ 2*|u|+A := by
  let D (i : Fin (m+1)) := dysonDistanceSq (u-x i) v
  have hD (i : Fin (m+1)) : 0 < D i := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hSum : (∑ i : Fin (m+1),(D i)⁻¹)=t⁻¹ := hMass
  have hFirst : dysonHeightFirst x u v=u*dysonHeightMass x u v-∑ i,x i/D i := by
    dsimp only [dysonHeightFirst,dysonHeightMass,D]
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hE : dysonGraphEdge t x u v=2*u-t*∑ i,x i/D i := by
    rw [dysonGraphEdge,hFirst,hMass]
    have htI : t*t⁻¹=1 := mul_inv_cancel₀ ht.ne'
    linear_combination u*htI
  have hSumAbs : |∑ i : Fin (m+1),x i/D i| ≤ A*t⁻¹ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hEach (i : Fin (m+1)) : |x i/D i| ≤ A*(D i)⁻¹ := by
      rw [abs_div,abs_of_pos (hD i),div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hX i) (inv_nonneg.mpr (hD i).le)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
    rw [←Finset.mul_sum,hSum] at h
    exact h
  have hWeighted : |t*∑ i : Fin (m+1),x i/D i| ≤ A := by
    rw [abs_mul,abs_of_pos ht]
    calc
      t*|∑ i : Fin (m+1),x i/D i| ≤ t*(A*t⁻¹) := mul_le_mul_of_nonneg_left hSumAbs ht.le
      _ = A := by field_simp
  rw [hE]
  calc
    _ ≤ |2*u|+|t*∑ i : Fin (m+1),x i/D i| := abs_sub _ _
    _ = 2*|u|+|t*∑ i : Fin (m+1),x i/D i| := by rw [abs_mul];norm_num
    _ ≤ 2*|u|+A := add_le_add_right hWeighted _

theorem abs_dysonGraphEdge_le_source_add_sqrt_count_time {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A) :
    |dysonGraphEdge t x u v| ≤ 3*A+2*Real.sqrt (criticalCount m*t) := by
  have hU := (Complex.abs_re_le_norm ((u:ℂ)+(v:ℂ)*I)).trans
    (norm_dysonSaddle_le_source_add_sqrt_count_time x ht hv hMass hX)
  simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero] at hU
  have hE := abs_dysonGraphEdge_le_two_abs_re_add_source x ht hv hMass hA hX
  linarith only [hU,hE]

theorem abs_dysonGraphEdge_le_five_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 0 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hAP : A ≤ P) :
    |dysonGraphEdge t x u v| ≤ 5*P := by
  have hProduct : criticalCount m*t ≤ P^2 := by
    simpa only [pow_two] using mul_le_mul hN hT ht.le hP
  have hSqrt : Real.sqrt (criticalCount m*t) ≤ P := Real.sqrt_le_iff.mpr ⟨hP,hProduct⟩
  have hE := abs_dysonGraphEdge_le_source_add_sqrt_count_time x ht hv hMass hA hX
  linarith only [hE,hAP,hSqrt]

end
end AggarwalHuang
