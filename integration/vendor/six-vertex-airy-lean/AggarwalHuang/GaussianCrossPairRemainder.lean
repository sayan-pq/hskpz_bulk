import AggarwalHuang.GaussianPairRemainder

/-!
# Gaussian bounds for the cross-conjugate-saddle count remainder
-/

namespace AggarwalHuang

open MeasureTheory Set Real

noncomputable section

theorem saddle_cross_prefactor_gaussian_le {N v : ℝ} (hN : 0 < N) (hv : 0 < v)
    (hNv : 1 ≤ N*v^3) (q : ℝ) :
    (|q|/v)*(v+|q|)*Real.exp (-(N*v/40)*q^2) ≤
      128*v*Real.exp (-(N*v/80)*q^2) := by
  let s := N*v*q^2/80
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hExp : 1+s ≤ Real.exp s := by simpa only [add_comm] using Real.add_one_le_exp s
  have hQ : q^2 ≤ N*v^3*q^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hNv (sq_nonneg q)
  have hAbs : (|q|/v)*(v+|q|) ≤ v/2+120*v*s := by
    apply (mul_le_mul_iff_left₀ hv).mp
    have hEq : ((|q|/v)*(v+|q|))*v = v*|q|+q^2 := by
      field_simp [hv.ne']
      nlinarith only [sq_abs q]
    rw [hEq]
    dsimp only [s]
    nlinarith only [sq_nonneg (|q|-v),sq_abs q,hQ]
  have hBound : (|q|/v)*(v+|q|) ≤ 128*v*Real.exp s := by
    have h := mul_le_mul_of_nonneg_left hExp (show 0 ≤ 128*v by positivity)
    nlinarith only [h,hAbs,mul_nonneg hv.le hs,hv]
  calc
    _ ≤ (128*v*Real.exp s)*Real.exp (-(N*v/40)*q^2) :=
      mul_le_mul_of_nonneg_right hBound (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      dsimp only [s]
      ring

theorem integral_saddle_cross_pair_gaussian_le {N v : ℝ} (hN : 0 < N) (hv : 0 < v)
    (hNv : 1 ≤ N*v^3) :
    let μ := (volume : Measure ℝ).prod volume
    let F (p : ℝ × ℝ) := N*(|p.1|/v)*(v+|p.1|)*
      Real.exp (-(N*v/40)*(p.1^2+p.2^2))
    Integrable F μ ∧ (∫ p : ℝ × ℝ, F p ∂μ) ≤ 10240*Real.pi := by
  intro μ F
  let a := N*v/80
  let B (p : ℝ × ℝ) := 128*N*v*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hB : Integrable B μ :=
    ((integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)).const_mul (128*N*v)
  have hBound (p : ℝ × ℝ) : ‖F p‖ ≤ B p := by
    have h := saddle_cross_prefactor_gaussian_le hN hv hNv p.1
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [F]; positivity)]
    dsimp only [F,B,a]
    rw [show -(N*v/40)*(p.1^2+p.2^2) =
      -(N*v/40)*p.1^2+-(N*v/40)*p.2^2 by ring,Real.exp_add]
    calc
      _ ≤ 128*N*v*(Real.exp (-(N*v/80)*p.1^2)*Real.exp (-(N*v/40)*p.2^2)) := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h hN.le) (Real.exp_nonneg (-(N*v/40)*p.2^2))
        convert hh using 1 <;> ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        apply Real.exp_le_exp.mpr
        have hz := mul_nonneg (mul_pos hN hv).le (sq_nonneg p.2)
        nlinarith only [hz]
  have hFI : Integrable F μ := hB.mono' (by dsimp only [F]; fun_prop) (ae_of_all _ hBound)
  refine ⟨hFI,(integral_mono_ae hFI hB (ae_of_all _ fun p =>
    (le_abs_self (F p)).trans (by simpa only [Real.norm_eq_abs] using hBound p))).trans ?_⟩
  have hInt : (∫ p : ℝ × ℝ, B p ∂μ) = 10240*Real.pi := by
    unfold μ
    rw [show B = (fun p : ℝ × ℝ => 128*N*v*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))) from rfl,
      integral_const_mul,integral_prod_mul (μ := volume) (ν := volume)
        (fun q : ℝ => Real.exp (-a*q^2)) (fun q : ℝ => Real.exp (-a*q^2))]
    rw [integral_gaussian a,← pow_two,Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]
    dsimp only [a]
    field_simp [hN.ne',hv.ne']
    norm_num
  exact hInt.le

theorem norm_integral_le_of_saddle_cross_pair_gaussian {N v C : ℝ}
    (hN : 0 < N) (hv : 0 < v) (hNv : 1 ≤ N*v^3) (hC : 0 ≤ C)
    (f : ℝ × ℝ → ℂ) (hf : AEStronglyMeasurable f ((volume : Measure ℝ).prod volume))
    (hBound : ∀ᵐ p ∂((volume : Measure ℝ).prod volume),
      ‖f p‖ ≤ C*(N*(|p.1|/v)*(v+|p.1|)*Real.exp (-(N*v/40)*(p.1^2+p.2^2)))) :
    Integrable f ((volume : Measure ℝ).prod volume) ∧
      ‖∫ p : ℝ × ℝ, f p ∂((volume : Measure ℝ).prod volume)‖ ≤ C*(10240*Real.pi) := by
  obtain ⟨hFI,hInt⟩ := integral_saddle_cross_pair_gaussian_le hN hv hNv
  have hI : Integrable f ((volume : Measure ℝ).prod volume) :=
    (hFI.const_mul C).mono' hf hBound
  refine ⟨hI,(norm_integral_le_of_norm_le (hFI.const_mul C) hBound).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hInt hC

end
end AggarwalHuang
