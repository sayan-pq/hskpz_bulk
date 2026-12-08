import AggarwalHuang.DysonCriticalPhaseContinuity
import AggarwalHuang.DysonGeneralHeightContour

/-! # Quantitative variation of the actual complex saddle value -/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def dysonCriticalPhase {m : ℕ} (x : Fin (m+1) → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) : ℂ :=
  finiteDysonPhase t E x
    (stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (E:ℂ))

theorem finiteDysonPhase_observation_sub {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) (z : ℂ) :
    finiteDysonPhase t a x z-finiteDysonPhase t b x z =
      ((b-a:ℝ):ℂ)/(t:ℂ)*(z-(((a+b)/2:ℝ):ℂ)) := by
  unfold finiteDysonPhase
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  ring

theorem abs_re_finiteDysonPhase_observation_sub_le {n : ℕ} (x : Fin n → ℝ)
    {t K : ℝ} (ht : 0 < t) (a b : ℝ) (z : ℂ) (hK : |z.re-b| ≤ K) :
    |(finiteDysonPhase t a x z).re-(finiteDysonPhase t b x z).re| ≤
      |a-b|/t*(K+|a-b|/2) := by
  have h := congrArg Complex.re (finiteDysonPhase_observation_sub x ht a b z)
  simp only [Complex.sub_re,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_div,zero_mul,sub_zero] at h
  rw [h,abs_mul,abs_div,abs_of_pos ht,abs_sub_comm b a]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    |z.re-(a+b)/2| = |(z.re-b)+(b-a)/2| := by congr 1;ring
    _ ≤ |z.re-b|+|(b-a)/2| := abs_add_le _ _
    _ ≤ K+|a-b|/2 := by
      simpa only [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_sub_comm b a] using
        add_le_add_left hK (|(b-a)/2|)

theorem abs_re_dysonCriticalPhase_sub_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |(dysonCriticalPhase x ht a).re-(dysonCriticalPhase x ht b).re| ≤
      |a-b|/t*(Real.sqrt (t*criticalCount m)+|a-b|/2) := by
  let W (E : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (E:ℂ)
  have hW (E : ℝ) : |(W E).re-E| ≤ Real.sqrt (t*criticalCount m) := by
    have hNorm := norm_stieltjesSubordination_sub_le_sqrt_mass
      (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (z := (E:ℂ)) (by simp)
    have hRe := Complex.abs_re_le_norm (W E-(E:ℂ))
    simp only [show (dysonEmpiricalLaw x : Measure ℝ).real univ=1 by simp,mul_one] at hNorm
    simp only [Complex.sub_re,Complex.ofReal_re] at hRe
    exact hRe.trans hNorm
  have hMinA := re_finiteDysonPhase_boundary_subordination_min_at x ht a b
  have hMinB := re_finiteDysonPhase_boundary_subordination_min_at x ht b a
  have hAB := abs_re_finiteDysonPhase_observation_sub_le x ht a b (W b) (hW b)
  have hBA := abs_re_finiteDysonPhase_observation_sub_le x ht b a (W a) (hW a)
  rw [abs_sub_comm b a] at hBA
  change (finiteDysonPhase t a x (W a)).re ≤ (finiteDysonPhase t a x (W b)).re at hMinA
  change (finiteDysonPhase t b x (W b)).re ≤ (finiteDysonPhase t b x (W a)).re at hMinB
  change |(finiteDysonPhase t a x (W a)).re-(finiteDysonPhase t b x (W b)).re| ≤ _
  exact abs_le.mpr ⟨by linarith only [hMinB,(abs_le.mp hBA).2],
    by linarith only [hMinA,(abs_le.mp hAB).2]⟩

theorem sqrt_count_time_div_time {N t : ℝ} (hN : 0 ≤ N) (ht : 0 < t) :
    Real.sqrt (t*N)/t = Real.sqrt (N/t) := by
  apply (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) ht.le) (Real.sqrt_nonneg _)).mp
  rw [div_pow,Real.sq_sqrt (mul_nonneg ht.le hN),Real.sq_sqrt (div_nonneg hN ht.le)]
  field_simp

theorem norm_dysonCriticalPhase_sub_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ‖dysonCriticalPhase x ht a-dysonCriticalPhase x ht b‖ ≤
      2*Real.sqrt (criticalCount m/t)*|a-b|+|a-b|^2/(2*t) := by
  have hRe := abs_re_dysonCriticalPhase_sub_le x ht a b
  have hIm := dysonCriticalImaginaryPhase_abs_sub_le x ht a b
  have hNorm := Complex.norm_le_abs_re_add_abs_im (dysonCriticalPhase x ht a-dysonCriticalPhase x ht b)
  simp only [Complex.sub_re,Complex.sub_im] at hNorm
  change |(dysonCriticalPhase x ht a).im-(dysonCriticalPhase x ht b).im| ≤ _ at hIm
  refine (hNorm.trans (add_le_add hRe hIm)).trans_eq ?_
  have hRoot := sqrt_count_time_div_time (criticalCount_pos m).le ht
  calc
    _ = |a-b| * (Real.sqrt (t*criticalCount m)/t)+|a-b|^2/(2*t)+
        Real.sqrt (criticalCount m/t)*|a-b| := by ring
    _ = _ := by rw [hRoot];ring

theorem norm_dysonCriticalPhase_sub_le_commonCap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t P a b : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hN : criticalCount m ≤ P)
    (hInv : t⁻¹ ≤ P) (hShift : |a-b| ≤ 1) :
    ‖dysonCriticalPhase x ht a-dysonCriticalPhase x ht b‖ ≤ 3*P*|a-b| := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hQ : criticalCount m/t ≤ P^2 := by
    simpa only [div_eq_mul_inv,pow_two] using mul_le_mul hN hInv (inv_nonneg.mpr ht.le) hP0
  have hRoot : Real.sqrt (criticalCount m/t) ≤ P := Real.sqrt_le_iff.mpr ⟨hP0,hQ⟩
  have hSquare : |a-b|^2 ≤ |a-b| := by nlinarith only [hShift,abs_nonneg (a-b)]
  have hRatio : |a-b|^2/(2*t) ≤ P*|a-b|/2 := by
    have h := mul_le_mul hSquare hInv (inv_nonneg.mpr ht.le) (abs_nonneg (a-b))
    convert (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)) using 1 <;> ring
  exact (norm_dysonCriticalPhase_sub_le x ht a b).trans (by
    nlinarith only [mul_le_mul_of_nonneg_right hRoot (abs_nonneg (a-b)),hRatio,
      mul_nonneg hP0 (abs_nonneg (a-b))])

end
end AggarwalHuang
