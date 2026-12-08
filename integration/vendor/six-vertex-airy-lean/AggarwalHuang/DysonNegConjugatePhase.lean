import AggarwalHuang.DysonCountConjugation

/-! # Exact upper-half-plane source reflection preserves the original phase colors -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem complex_log_neg_conj_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-conj z)=conj (Complex.log z)+(Real.pi:ℂ)*I := by
  have hArg : Complex.arg z ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')).ne
  apply Complex.ext
  · simp only [Complex.log_re,norm_neg,Complex.norm_conj,Complex.add_re,Complex.conj_re,
      Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,
      Complex.I_im,zero_mul,sub_zero,add_zero]
  · rw [Complex.log_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg
      (by simpa only [Complex.conj_im] using neg_neg_of_pos hz),Complex.arg_conj,if_neg hArg]
    simp only [Complex.add_im,Complex.conj_im,Complex.log_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]

theorem finiteDysonPhase_neg_conj_source {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    finiteDysonPhase t (-E) (fun i => -x i) (-conj z)=
      conj (finiteDysonPhase t E x z)+(n:ℂ)*(Real.pi:ℂ)*I := by
  have hTerm (i : Fin n) : Complex.log (-conj z-((-x i:ℝ):ℂ))=
      conj (Complex.log (z-(x i:ℂ)))+(Real.pi:ℂ)*I := by
    rw [show -conj z-((-x i:ℝ):ℂ)= -conj (z-(x i:ℂ)) by
      simp only [Complex.ofReal_neg,map_sub,Complex.conj_ofReal];ring]
    apply complex_log_neg_conj_of_im_pos
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hz
  unfold finiteDysonPhase
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib]
  simp only [map_add,map_div₀,map_pow,map_sub,Complex.conj_ofReal,Complex.ofReal_neg,
    ←map_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem finiteDysonPhase_neg_conj_source_difference {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im) :
    finiteDysonPhase t (-E) (fun i => -x i) (-conj w)-
      finiteDysonPhase t (-E) (fun i => -x i) (-conj z)=
        conj (finiteDysonPhase t E x w-finiteDysonPhase t E x z) := by
  rw [finiteDysonPhase_neg_conj_source x t E hw,finiteDysonPhase_neg_conj_source x t E hz,map_sub]
  ring

end
end AggarwalHuang
