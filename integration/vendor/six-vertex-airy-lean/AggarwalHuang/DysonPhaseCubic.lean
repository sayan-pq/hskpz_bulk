import AggarwalHuang.DysonVerticalPhase
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Cubic expansion at the deformed Dyson edge

The displacement can be complex. The remainder is controlled by the
fourth reciprocal moment while the displacement stays within half the
distance to the initial particles.
-/

namespace AggarwalHuang

open scoped BigOperators

private theorem log_cubic_remainder {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1+z)-(z-z^2/2+z^3/3)‖ ≤ ‖z‖^4/2 := by
  have h := Complex.norm_log_sub_logTaylor_le 3 (lt_of_le_of_lt hz (by norm_num))
  have hT : Complex.logTaylor 4 z = z-z^2/2+z^3/3 := by
    norm_num [Complex.logTaylor_succ,Complex.logTaylor_zero]
    ring
  rw [show 3+1 = 4 by norm_num,hT] at h
  norm_num only [Nat.cast_ofNat] at h
  refine h.trans ?_
  have hInv : (1-‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖z‖)]
    linarith
  calc
    ‖z‖^4 * (1-‖z‖)⁻¹ / 4 ≤ ‖z‖^4 * 2 / 4 := by
      gcongr
    _ = ‖z‖^4/2 := by ring

private theorem log_shifted_cubic_remainder {d : ℝ} (hd : 0 < d)
    {w : ℂ} (hw : ‖w‖ ≤ d/2) :
    ‖Complex.log ((d:ℂ)+w)-(Real.log d:ℂ)-
        (w/(d:ℂ)-w^2/(2*(d:ℂ)^2)+w^3/(3*(d:ℂ)^3))‖ ≤
      (‖w‖^4/2)*(d^4)⁻¹ := by
  have hdc : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hNorm : ‖w/(d:ℂ)‖ = ‖w‖/d := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have hz : ‖w/(d:ℂ)‖ ≤ 1/2 := by
    rw [hNorm,div_le_iff₀ hd]
    linarith
  have hn : 1+w/(d:ℂ) ≠ 0 := by
    intro h
    have hw' : w/(d:ℂ) = -1 := eq_neg_of_add_eq_zero_right h
    rw [hw',norm_neg,norm_one] at hz
    norm_num at hz
  have hlog : Complex.log ((d:ℂ)+w) =
      (Real.log d:ℂ)+Complex.log (1+w/(d:ℂ)) := by
    rw [← Complex.log_ofReal_mul hd hn]
    congr 1
    field_simp [hdc]
  rw [hlog,add_sub_cancel_left]
  have hP : w/(d:ℂ)-w^2/(2*(d:ℂ)^2)+w^3/(3*(d:ℂ)^3) =
      w/(d:ℂ)-(w/(d:ℂ))^2/2+(w/(d:ℂ))^3/3 := by
    rw [div_pow,div_pow]
    field_simp [hdc]
  have hR : ‖w/(d:ℂ)‖^4/2 = (‖w‖^4/2)*(d^4)⁻¹ := by
    rw [hNorm,div_pow]
    ring
  rw [hP,← hR]
  exact log_cubic_remainder hz

theorem finiteDysonPhase_cubic_remainder {n : ℕ} {a t E : ℝ}
    {x : Fin n → ℝ} (ht : 0 < t) (ha : ∀ i, x i < a)
    (hEdge : E = a+t*finiteDysonReciprocalMoment x a 1)
    (hMass : finiteDysonReciprocalMoment x a 2 = t⁻¹)
    {w : ℂ} (hw : ∀ i, ‖w‖ ≤ (a-x i)/2) :
    ‖finiteDysonPhase t E x ((a:ℂ)+w)-finiteDysonPhase t E x a-
        (finiteDysonReciprocalMoment x a 3:ℂ)*w^3/3‖ ≤
      (‖w‖^4/2)*finiteDysonReciprocalMoment x a 4 := by
  let d (i : Fin n) := a-x i
  let P (i : Fin n) :=
    w/(d i:ℂ)-w^2/(2*(d i:ℂ)^2)+w^3/(3*(d i:ℂ)^3)
  have hS (k : ℕ) : (finiteDysonReciprocalMoment x a k:ℂ) =
      ∑ i, (((d i:ℂ)^k)⁻¹) := by
    simp only [finiteDysonReciprocalMoment,Complex.ofReal_sum,Complex.ofReal_inv,
      Complex.ofReal_pow,d]
  have hP : (∑ i, P i) =
      w*(finiteDysonReciprocalMoment x a 1:ℂ)-
      w^2/2*(finiteDysonReciprocalMoment x a 2:ℂ)+
      w^3/3*(finiteDysonReciprocalMoment x a 3:ℂ) := by
    simp only [P,hS,pow_one,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hQ :
      (((a:ℂ)+w-(E:ℂ))^2/((2*t:ℝ):ℂ))-(((a:ℂ)-(E:ℂ))^2/((2*t:ℝ):ℂ))+
        ∑ i, P i =
      (finiteDysonReciprocalMoment x a 3:ℂ)*w^3/3 := by
    have htc : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [hP,hMass,hEdge]
    push_cast
    field_simp [htc]
    ring
  have hCast (i : Fin n) : ((a:ℂ)+w-(x i:ℂ)) = (d i:ℂ)+w := by
    simp only [d,Complex.ofReal_sub]
    ring
  have hLog (i : Fin n) : Complex.log ((a:ℂ)-(x i:ℂ)) = (Real.log (d i):ℂ) := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_log (sub_nonneg.mpr (ha i).le) |>.symm
  simp only [finiteDysonPhase,hCast,hLog,← hQ]
  rw [show ∀ q r u v p : ℂ, (q+r)-(u+v)-(q-u+p) = r-v-p by intros; ring,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    finiteDysonReciprocalMoment,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    log_shifted_cubic_remainder (sub_pos.mpr (ha i)) (hw i))

end AggarwalHuang
