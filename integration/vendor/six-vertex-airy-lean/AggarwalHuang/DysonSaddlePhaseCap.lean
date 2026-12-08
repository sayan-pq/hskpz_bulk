import AggarwalHuang.DysonMidquantileHeightBound
import AggarwalHuang.DysonSaddleSourceBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An explicit polynomial cap for the actual phase at a mass saddle

Every source is at least sqrt(time) away from a genuine positive
mass saddle.  Together with an upper coordinate cap this bounds each
real logarithm and each principal argument, hence the full phase.
-/

namespace AggarwalHuang

open Complex

noncomputable section

theorem norm_log_sub_dysonSaddle_le_seven_commonCap {n : ℕ}
    (x : Fin n → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1 ≤ P) (hInvT : t⁻¹ ≤ P)
    (hA : A ≤ P) (hx : ∀ i,|x i| ≤ A)
    (hS : ‖stieltjesSpectralPoint u v‖ ≤ 2*P) (i : Fin n) :
    ‖Complex.log (stieltjesSpectralPoint u v-(x i:ℂ))‖ ≤ 7*P := by
  let r := ‖stieltjesSpectralPoint u v-(x i:ℂ)‖
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hDist : Real.sqrt t ≤ r := sqrt_time_le_norm_sub_dysonSaddle x ht hv hMass i
  have hr : 0 < r := (Real.sqrt_pos.mpr ht).trans_le hDist
  have hrUpper : r ≤ 3*P := by
    have h := norm_sub_le (stieltjesSpectralPoint u v) (x i:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    dsimp only [r]
    linarith [hx i]
  have hSq : t ≤ r^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg t) hDist 2
    rwa [Real.sq_sqrt ht.le] at h
  have hInvSq : (r⁻¹)^2 ≤ P := by
    have h := (inv_le_inv₀ (sq_pos_of_pos hr) ht).mpr hSq
    rw [←inv_pow] at h
    exact h.trans hInvT
  have hrInv : r⁻¹ ≤ P := by
    by_contra h
    have hLT : P < r⁻¹ := lt_of_not_ge h
    have hSquare := mul_self_lt_mul_self hP0 hLT
    nlinarith only [hSquare,hInvSq,hP]
  have hLog : |Real.log r| ≤ 3*P := by
    rw [abs_le]
    constructor
    · have h := Real.neg_inv_le_log hr.le
      linarith
    · exact (Real.log_le_self hr.le).trans hrUpper
  have hArg : |Complex.arg (stieltjesSpectralPoint u v-(x i:ℂ))| ≤ 4*P :=
    (Complex.abs_arg_le_pi _).trans (by linarith [Real.pi_lt_four])
  calc
    _ ≤ |(Complex.log (stieltjesSpectralPoint u v-(x i:ℂ))).re|+
        |(Complex.log (stieltjesSpectralPoint u v-(x i:ℂ))).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log r|+|Complex.arg (stieltjesSpectralPoint u v-(x i:ℂ))| := by
      rw [Complex.log_re,Complex.log_im]
    _ ≤ 3*P+4*P := add_le_add hLog hArg
    _ = _ := by ring

/-- Polynomial phase cap with an explicit coordinate bound; the
coordinate bound is discharged by the separate source-geometry lemma. -/
theorem norm_dysonSaddlePhase_le_commonCap_of_norm_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v E A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1 ≤ P) (hN : criticalCount m ≤ P)
    (hInvT : t⁻¹ ≤ P) (hA : 0 ≤ A) (hAP : A ≤ P) (hx : ∀ i,|x i| ≤ A)
    (hE : |E| ≤ P) (hS : ‖stieltjesSpectralPoint u v‖ ≤ 2*P) :
    ‖finiteDysonPhase t E x (stieltjesSpectralPoint u v)‖ ≤ 32*P^3 := by
  have hP0 : 0 ≤ P := hA.trans hAP
  have hLogs : ‖∑ i,Complex.log (stieltjesSpectralPoint u v-(x i:ℂ))‖ ≤ 7*P^2 := by
    calc
      _ ≤ ∑ i,‖Complex.log (stieltjesSpectralPoint u v-(x i:ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (m+1),7*P := Finset.sum_le_sum fun i _ =>
        norm_log_sub_dysonSaddle_le_seven_commonCap x ht hv hMass hP hInvT hAP hx hS i
      _ = criticalCount m*(7*P) := by simp [criticalCount,nsmul_eq_mul]
      _ ≤ P*(7*P) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by ring
  have hDiff : ‖stieltjesSpectralPoint u v-(E:ℂ)‖ ≤ 3*P := by
    have h := norm_sub_le (stieltjesSpectralPoint u v) (E:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  have hQuad : ‖(stieltjesSpectralPoint u v-(E:ℂ))^2/((2*t:ℝ):ℂ)‖ ≤ 9*P^3 := by
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*t)]
    calc
      _ ≤ (3*P)^2/(2*t) := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hDiff 2) (by positivity)
      _ ≤ (3*P)^2/t := div_le_div_of_nonneg_left (sq_nonneg _) ht (by linarith)
      _ = (3*P)^2*t⁻¹ := div_eq_mul_inv _ _
      _ ≤ (3*P)^2*P := mul_le_mul_of_nonneg_left hInvT (sq_nonneg _)
      _ = _ := by ring
  have hPowers : P^2 ≤ P^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hP) (sq_nonneg P)]
  have hNorm := norm_add_le ((stieltjesSpectralPoint u v-(E:ℂ))^2/((2*t:ℝ):ℂ))
    (∑ i,Complex.log (stieltjesSpectralPoint u v-(x i:ℂ)))
  change ‖(stieltjesSpectralPoint u v-(E:ℂ))^2/((2*t:ℝ):ℂ)+
    ∑ i,Complex.log (stieltjesSpectralPoint u v-(x i:ℂ))‖ ≤ _
  nlinarith only [hNorm,hQuad,hLogs,hPowers,pow_nonneg hP0 3]

/-- The actual mass equation and bounded sources internally supply
the saddle-coordinate cap.  Every hypothesis is an explicit source,
rank, time, inverse-time, or observation bound. -/
theorem norm_dysonSaddlePhase_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v E A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1 ≤ P) (hN : criticalCount m ≤ P)
    (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hA : 0 ≤ A) (hAP : A ≤ P)
    (hx : ∀ i,|x i| ≤ A) (hE : |E| ≤ P) :
    ‖finiteDysonPhase t E x (stieltjesSpectralPoint u v)‖ ≤ 32*P^3 := by
  have hS : ‖stieltjesSpectralPoint u v‖ ≤ 2*P :=
    norm_dysonSaddle_le_two_commonCap x ht hv hMass hx (zero_le_one.trans hP) hN hT hAP
  exact norm_dysonSaddlePhase_le_commonCap_of_norm_bound x ht hv hMass hP hN hInvT hA hAP hx hE hS

end
end AggarwalHuang
