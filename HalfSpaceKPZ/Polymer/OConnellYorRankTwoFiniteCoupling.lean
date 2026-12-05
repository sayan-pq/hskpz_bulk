module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFinitePaths
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Uniform same-noise coupling of finite two-line Toda trajectories -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped NNReal Interval

namespace HalfSpaceKPZ.Polymer

private theorem log_exp_add_le (x y A : ℝ) (hA : 0 ≤ A) {d : ℝ} (hd : 0 ≤ d) (hxy : x ≤ y+d) :
    log (exp x+A) ≤ log (exp y+A)+d := by
  have hPos : 0 < exp x+A := add_pos_of_pos_of_nonneg (exp_pos _) hA
  have hPos' : 0 < exp y+A := add_pos_of_pos_of_nonneg (exp_pos _) hA
  have hExp : exp x ≤ exp y*exp d := by
    rw [← exp_add]
    exact exp_le_exp.mpr hxy
  have hScale : A ≤ A*exp d := le_mul_of_one_le_right hA (one_le_exp hd)
  have hBound : exp x+A ≤ (exp y+A)*exp d := by linarith
  have hLog := log_le_log hPos hBound
  rwa [log_mul hPos'.ne' (exp_pos _).ne',log_exp] at hLog

private theorem abs_log_exp_add_sub (x y A : ℝ) (hA : 0 ≤ A) :
    |log (exp x+A)-log (exp y+A)| ≤ |x-y| := by
  have h₁ := log_exp_add_le x y A hA (abs_nonneg _) (by linarith [le_abs_self (x-y)])
  have h₂ := log_exp_add_le y x A hA (abs_nonneg _) (by linarith [neg_abs_le (x-y)])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem oyRankTwoCarrierStep_first_eq (T : ℝ≥0) (x v : ℝ) (p : C(ℝ≥0,ℝ)) :
    (oyRankTwoCarrierStep T x v p).1 =
      v-p T/√2+log (exp (x-v)+∫ s in 0..(T:ℝ), exp (2*(p s.toNNReal/√2))) := by
  let A := ∫ s in 0..(T:ℝ), exp (2*(p s.toNNReal/√2))
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg T.property (fun _ _ ↦ exp_nonneg _)
  have hPos : 0 < exp (x-v)+A := add_pos_of_pos_of_nonneg (exp_pos _) hA
  have hI : (∫ s in 0..(T:ℝ), exp (2*(v+p s.toNNReal/√2))) = exp (2*v)*A := by
    have h (s : ℝ) : exp (2*(v+p s.toNNReal/√2)) = exp (2*v)*exp (2*(p s.toNNReal/√2)) := by
      rw [← exp_add]
      congr 1
      ring
    simp_rw [h,intervalIntegral.integral_const_mul,A]
  change log (exp (x+v)+(∫ s in 0..(T:ℝ), exp (2*(v+p s.toNNReal/√2))))-(v+p (T:ℝ).toNNReal/√2) = _
  rw [Real.toNNReal_coe,hI,show exp (x+v) = exp (2*v)*exp (x-v) by rw [← exp_add]; congr 1; ring,
    ← mul_add,log_mul (exp_pos _).ne' hPos.ne',log_exp]
  change 2*v+log (exp (x-v)+A)-(v+p T/√2) = v-p T/√2+log (exp (x-v)+A)
  ring

/-- The two-line carrier is uniformly stable in its initial observed
and hidden relative coordinates under the same Brownian input. -/
theorem oyRankTwoCarrierStep_first_stability (T : ℝ≥0) (x y v u : ℝ) (p : C(ℝ≥0,ℝ)) :
    |(oyRankTwoCarrierStep T x v p).1-(oyRankTwoCarrierStep T y u p).1| ≤ |x-y|+2*|v-u| := by
  let A := ∫ s in 0..(T:ℝ), exp (2*(p s.toNNReal/√2))
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg T.property (fun _ _ ↦ exp_nonneg _)
  have hLog := abs_le.mp (abs_log_exp_add_sub (x-v) (y-u) A hA)
  have hDiff : |(x-v)-(y-u)| ≤ |x-y|+|v-u| := by
    rw [show (x-v)-(y-u) = (x-y)-(v-u) by ring]
    simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le (x-y) 0 (v-u))
  have hv := abs_le.mp (show |v-u| ≤ |v-u| from le_rfl)
  rw [oyRankTwoCarrierStep_first_eq,oyRankTwoCarrierStep_first_eq]
  change |(v-p T/√2+log (exp (x-v)+A))-(u-p T/√2+log (exp (y-u)+A))| ≤ _
  exact abs_le.mpr ⟨by linarith [hLog.1,hDiff,hv.1],by linarith [hLog.2,hDiff,hv.2]⟩

/-- Coupling the two finite-start lower paths with the same drivers
controls every observation time by the difference of the initial rows. -/
theorem oyRankTwoFinitePaths_stability (c c' x x' v v' : ℝ) (p q : C(ℝ≥0,ℝ))
    (i : Fin 2) (t : ℝ) :
    |oyRankTwoFinitePaths c x v p q i t-oyRankTwoFinitePaths c' x' v' p q i t| ≤ |c-c'|+|x-x'|+2*|v-v'| := by
  have h := abs_le.mp (oyRankTwoCarrierStep_first_stability t.toNNReal x x' v v' q)
  have hC := abs_le.mp (show |c-c'| ≤ |c-c'| from le_rfl)
  fin_cases i
  · change |c+(√2)⁻¹*p t.toNNReal+(oyRankTwoCarrierStep t.toNNReal x v q).1-
      (c'+(√2)⁻¹*p t.toNNReal+(oyRankTwoCarrierStep t.toNNReal x' v' q).1)| ≤ _
    exact abs_le.mpr ⟨by linarith [h.1,hC.1],by linarith [h.2,hC.2]⟩
  · change |c+(√2)⁻¹*p t.toNNReal-(oyRankTwoCarrierStep t.toNNReal x v q).1-
      (c'+(√2)⁻¹*p t.toNNReal-(oyRankTwoCarrierStep t.toNNReal x' v' q).1)| ≤ _
    exact abs_le.mpr ⟨by linarith [h.2,hC.1],by linarith [h.1,hC.2]⟩

end HalfSpaceKPZ.Polymer
