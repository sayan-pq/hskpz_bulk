import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The vertical decay of the finite Dyson phase

The derivative conditions at the regular edge cancel the linear and
quadratic terms. To its right the vertical contour has a Gaussian
bound, with a coefficient given by the second reciprocal moment.
-/

namespace AggarwalHuang

open Complex
open scoped BigOperators

noncomputable section

def finiteDysonPhase {n : ℕ} (t E : ℝ) (x : Fin n → ℝ) (w : ℂ) : ℂ :=
  (w-(E:ℂ))^2/((2*t:ℝ):ℂ)+∑ i, Complex.log (w-(x i:ℂ))

def finiteDysonReciprocalMoment {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  ∑ i, ((a-x i)^k)⁻¹

def finiteDysonRealPhase {n : ℕ} (t E : ℝ) (x : Fin n → ℝ) (a : ℝ) : ℝ :=
  (a-E)^2/(2*t)+∑ i, Real.log (a-x i)

theorem hasDerivAt_finiteDysonRealPhase {n : ℕ} {a t E : ℝ} {x : Fin n → ℝ}
    (ht : t ≠ 0) (ha : ∀ i, x i < a) :
    HasDerivAt (finiteDysonRealPhase t E x)
      ((a-E)/t+finiteDysonReciprocalMoment x a 1) a := by
  have hQ := (((hasDerivAt_id a).sub_const E).pow 2).div_const (2*t)
  have hLog (i : Fin n) :=
    (Real.hasDerivAt_log (sub_pos.mpr (ha i)).ne').comp a ((hasDerivAt_id a).sub_const (x i))
  have hSum : HasDerivAt (fun b => ∑ i, Real.log (b-x i))
      (finiteDysonReciprocalMoment x a 1) a := by
    unfold finiteDysonReciprocalMoment
    simp only [pow_one]
    exact HasDerivAt.fun_sum fun i _ => by
      simpa only [Function.comp_def,id_eq,mul_one] using hLog i
  have hD := hQ.add hSum
  norm_num only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hD
  convert hD using 1
  · rfl
  · field_simp [ht]

theorem hasDerivAt_finiteDysonReciprocalMoment {n : ℕ} {a : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i, x i < a) (k : ℕ) :
    HasDerivAt (fun b => finiteDysonReciprocalMoment x b (k+1))
      (-(k+1:ℝ)*finiteDysonReciprocalMoment x a (k+2)) a := by
  unfold finiteDysonReciprocalMoment
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hp := ((hasDerivAt_id a).sub_const (x i)).pow (k+1)
  have h := hp.inv (pow_ne_zero _ (sub_pos.mpr (ha i)).ne')
  simp only [id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one] at h
  convert h using 1
  have hn : a-x i ≠ 0 := (sub_pos.mpr (ha i)).ne'
  change -(k+1:ℝ)*((a-x i)^(k+2))⁻¹ =
    -((k+1:ℝ)*(a-x i)^k)/((a-x i)^(k+1))^2
  rw [pow_succ (a-x i) (k+1),pow_succ (a-x i) k]
  field_simp [hn,pow_ne_zero k hn]

theorem hasDerivAt_finiteDysonPhaseSlope {n : ℕ} {a t E : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i, x i < a) :
    HasDerivAt (fun b => (b-E)/t+finiteDysonReciprocalMoment x b 1)
      (t⁻¹-finiteDysonReciprocalMoment x a 2) a := by
  have h := (((hasDerivAt_id a).sub_const E).div_const t).add
    (hasDerivAt_finiteDysonReciprocalMoment ha 0)
  simpa only [id_eq,Nat.cast_zero,zero_add,one_div,neg_mul,one_mul,sub_eq_add_neg] using! h

theorem hasDerivAt_finiteDysonPhaseCurvature {n : ℕ} {a t : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i, x i < a) :
    HasDerivAt (fun b => t⁻¹-finiteDysonReciprocalMoment x b 2)
      (2*finiteDysonReciprocalMoment x a 3) a := by
  have h := (hasDerivAt_const a t⁻¹).sub (hasDerivAt_finiteDysonReciprocalMoment ha 1)
  convert h using 1
  norm_num

private theorem log_vertical_diff {d : ℝ} (hd : 0 < d) (b : ℝ) :
    (Complex.log ((d:ℂ)+I*(b:ℂ))).re-Real.log d = Real.log (1+b^2/d^2)/2 := by
  let z : ℂ := (d:ℂ)+I*(b:ℂ)
  have hr : z.re = d := by simp [z,Complex.add_re,Complex.mul_re]
  have hi : z.im = b := by simp [z,Complex.add_im,Complex.mul_im]
  have hNorm : ‖z‖^2 = d^2+b^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hr,hi]
    ring
  have hEq : ‖z‖^2/d^2 = 1+b^2/d^2 := by
    rw [hNorm]
    field_simp [hd.ne']
  have hZ : z ≠ 0 := fun h => hd.ne' (hr.symm.trans (by rw [h]; simp))
  change (Complex.log z).re-Real.log d = _
  rw [Complex.log_re,← hEq,Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr hZ))
    (pow_ne_zero _ hd.ne'),Real.log_pow,Real.log_pow]
  norm_num
  ring

private theorem quadratic_vertical_diff {t E a b : ℝ} :
    (((a:ℂ)+I*(b:ℂ)-(E:ℂ))^2/((2*t:ℝ):ℂ)).re-
      (((a:ℂ)-(E:ℂ))^2/((2*t:ℝ):ℂ)).re = -b^2/(2*t) := by
  simp only [Complex.div_ofReal_re,pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,sub_zero,add_zero,one_mul,zero_add]
  ring

theorem finiteDysonPhase_vertical_difference {n : ℕ} {t E a : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i, x i < a) (b : ℝ) :
    (finiteDysonPhase t E x ((a:ℂ)+I*(b:ℂ))).re-(finiteDysonPhase t E x a).re =
      -b^2/(2*t)+∑ i, Real.log (1+b^2/(a-x i)^2)/2 := by
  simp only [finiteDysonPhase,Complex.add_re,Complex.re_sum]
  rw [show ∀ q r u v : ℝ, (q+r)-(u+v) = (q-u)+(r-v) by intros; ring,
    quadratic_vertical_diff,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.log_re ((a:ℂ)-(x i:ℂ)),← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (ha i))]
  have he : (a:ℂ)+I*(b:ℂ)-(x i:ℂ) = ((a-x i:ℝ):ℂ)+I*(b:ℂ) := by
    push_cast
    ring
  rw [he,log_vertical_diff (sub_pos.mpr (ha i))]

theorem finiteDysonPhase_vertical_le {n : ℕ} {t E a : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i, x i < a) (b : ℝ) :
    (finiteDysonPhase t E x ((a:ℂ)+I*(b:ℂ))).re-(finiteDysonPhase t E x a).re ≤
      -(b^2/2)*(t⁻¹-finiteDysonReciprocalMoment x a 2) := by
  rw [finiteDysonPhase_vertical_difference ha]
  have h (i : Fin n) :
      Real.log (1+b^2/(a-x i)^2)/2 ≤ (b^2/2)*((a-x i)^2)⁻¹ := by
    have hp : 0 < 1+b^2/(a-x i)^2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hLog := Real.log_le_sub_one_of_pos hp
    rw [show (b^2/2)*((a-x i)^2)⁻¹ = (b^2/(a-x i)^2)/2 by ring]
    linarith
  refine add_le_add_right (Finset.sum_le_sum fun i _ => h i) _ |>.trans_eq ?_
  rw [← Finset.mul_sum,finiteDysonReciprocalMoment]
  ring

private theorem inverse_sq_shift_drop {d : ℝ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    2*u*((d+u)^3)⁻¹ ≤ (d^2)⁻¹-((d+u)^2)⁻¹ := by
  have hdu : 0 < d+u := add_pos_of_pos_of_nonneg hd hu
  have hp : 0 < d^2*(d+u)^3 := mul_pos (pow_pos hd _) (pow_pos hdu _)
  refine le_of_mul_le_mul_right ?_ hp
  have h₀ : 2*u*((d+u)^3)⁻¹*(d^2*(d+u)^3) = 2*u*d^2 := by
    field_simp [hdu.ne']
  have h₁ : ((d^2)⁻¹-((d+u)^2)⁻¹)*(d^2*(d+u)^3) = (d+u)^3-d^2*(d+u) := by
    field_simp [hd.ne',hdu.ne']
  rw [h₀,h₁]
  have h : 0 ≤ u^2*(3*d+u) := mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith only [h]

theorem finiteDysonReciprocalMoment_two_drop {n : ℕ} {a : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i, x i < a) {u : ℝ} (hu : 0 ≤ u) :
    2*u*finiteDysonReciprocalMoment x (a+u) 3 ≤
      finiteDysonReciprocalMoment x a 2-finiteDysonReciprocalMoment x (a+u) 2 := by
  simp only [finiteDysonReciprocalMoment,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show a+u-x i = (a-x i)+u by ring]
  exact inverse_sq_shift_drop (sub_pos.mpr (ha i)) hu

/-- The shifted vertical contour has Gaussian decay from the cubic
coefficient of the phase evaluated at the shifted position. -/
theorem finiteDysonPhase_shifted_vertical_le {n : ℕ} {t E a : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i, x i < a) (hEdge : finiteDysonReciprocalMoment x a 2 = t⁻¹)
    {u : ℝ} (hu : 0 ≤ u) (b : ℝ) :
    (finiteDysonPhase t E x (((a+u:ℝ):ℂ)+I*(b:ℂ))).re-
      (finiteDysonPhase t E x (a+u:ℝ)).re ≤
      -u*finiteDysonReciprocalMoment x (a+u) 3*b^2 := by
  have h := finiteDysonReciprocalMoment_two_drop ha hu
  rw [hEdge] at h
  refine (finiteDysonPhase_vertical_le (fun i => (ha i).trans_le
    (le_add_of_nonneg_right hu)) b).trans ?_
  calc
    _ ≤ -(b^2/2)*(2*u*finiteDysonReciprocalMoment x (a+u) 3) :=
      mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num)))
    _ = _ := by ring

end

end AggarwalHuang
