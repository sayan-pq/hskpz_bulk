import AggarwalHuang.TallDensityMeshBudgets
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rounding the logarithmic modulus on a time mesh
-/

namespace AggarwalHuang

open Set

noncomputable section

/-- A fixed logarithm large enough for monotonicity throughout the
rescaled time window and its mesh extension. -/
def tallDensityLogModulus (x : ℝ) : ℝ := x*(Real.log (100/x))^2

theorem tallDensityLogModulus_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tallDensityLogModulus x :=
  mul_nonneg hx (sq_nonneg _)

private theorem exp_two_lt_ten : Real.exp 2 < 10 := by
  have h : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  nlinarith only [mul_lt_mul_of_pos_left h (Real.exp_pos 1),
    mul_lt_mul_of_pos_left h (show (0:ℝ)<3 by norm_num)]

private theorem log_modulus_at_least_two {x : ℝ} (hx : 0 < x) (hx' : x < 10) :
    2 ≤ Real.log (100/x) := by
  have h : 10 ≤ 100/x := (le_div_iff₀ hx).mpr (by linarith only [hx'])
  rw [← Real.log_exp 2]
  exact Real.log_le_log (Real.exp_pos _) (exp_two_lt_ten.le.trans h)

private theorem deriv_tallDensityLogModulus {x : ℝ} (hx : 0 < x) :
    HasDerivAt tallDensityLogModulus ((Real.log (100/x))^2-2*Real.log (100/x)) x := by
  have hDiv : HasDerivAt (fun y : ℝ => 100/y) (-100/x^2) x := by
    have h := (hasDerivAt_const x (100:ℝ)).div (hasDerivAt_id x) hx.ne'
    convert h using 1 <;> first | rfl | simp [id_eq]
  have h' : HasDerivAt (fun y : ℝ => Real.log (100/y)) (-x⁻¹) x := by
    have h := hDiv.log (div_ne_zero (by norm_num : (100:ℝ) ≠ 0) hx.ne')
    convert h using 1
    field_simp [hx.ne']
  have h'' := (hasDerivAt_id x).mul (h'.pow 2)
  convert h'' using 1
  · rfl
  · simp only [Pi.pow_apply,id_eq,mul_one,one_mul,pow_one,Nat.cast_ofNat,Nat.reduceSub]
    field_simp [hx.ne']
    ring

private theorem tallDensityLogModulus_monoOn : MonotoneOn tallDensityLogModulus (Ioo 0 10) := by
  have hD : DifferentiableOn ℝ tallDensityLogModulus (Ioo 0 10) :=
    fun x hx => (deriv_tallDensityLogModulus hx.1).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hD.continuousOn
    (by rw [isOpen_Ioo.interior_eq]; exact hD) ?_
  rw [isOpen_Ioo.interior_eq]
  intro x hx
  rw [(deriv_tallDensityLogModulus hx.1).deriv,show ∀ y : ℝ, y^2-2*y = y*(y-2) from fun _ => by ring]
  have h := log_modulus_at_least_two hx.1 hx.2
  exact mul_nonneg (by linarith only [h]) (sub_nonneg.mpr h)

theorem tallDensityLogModulus_subadditive {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b < 10) :
    tallDensityLogModulus (a+b) ≤ tallDensityLogModulus a+tallDensityLogModulus b := by
  rcases ha.eq_or_lt with h₀ | ha
  · simp [← h₀,tallDensityLogModulus]
  rcases hb.eq_or_lt with h₀ | hb
  · simp [← h₀,tallDensityLogModulus]
  have hv := add_pos ha hb
  have hLog : 0 ≤ Real.log (100/(a+b)) := (show (0:ℝ) ≤ 2 by norm_num).trans
    (log_modulus_at_least_two hv h)
  have hA := Real.log_le_log (div_pos (by norm_num : 0<(100:ℝ)) hv)
    (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (100:ℝ)) ha (le_add_of_nonneg_right hb.le))
  have hB := Real.log_le_log (div_pos (by norm_num : 0<(100:ℝ)) hv)
    (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (100:ℝ)) hb (le_add_of_nonneg_left ha.le))
  unfold tallDensityLogModulus
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog hA _) ha.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog hB _) hb.le)

theorem tallDensityLogModulus_rounding {d e d' : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hd' : 0 ≤ d') (hR : d' ≤ d+e) (h : d+e < 10) :
    tallDensityLogModulus d' ≤ tallDensityLogModulus d+tallDensityLogModulus e := by
  rcases hd'.eq_or_lt with h₀ | h'
  · have hN := add_nonneg (tallDensityLogModulus_nonneg hd) (tallDensityLogModulus_nonneg he)
    simpa only [← h₀,tallDensityLogModulus,zero_mul] using hN
  exact (tallDensityLogModulus_monoOn ⟨h',hR.trans_lt h⟩ ⟨h'.trans_le hR,h⟩ hR).trans
    (tallDensityLogModulus_subadditive hd he h)

theorem tallDensityLogModulus_le_sqrt {x : ℝ} (hx : 0 ≤ x) (hx' : x < 10) :
    tallDensityLogModulus x ≤ 160*Real.sqrt x := by
  rcases hx.eq_or_lt with h₀ | hx
  · simp [← h₀,tallDensityLogModulus]
  have hA : 0 < 100/x := div_pos (by norm_num) hx
  have hLog : 0 ≤ Real.log (100/x) := (show (0:ℝ) ≤ 2 by norm_num).trans
    (log_modulus_at_least_two hx hx')
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hLog (log_le_rpow_div hA (by norm_num : 0 < (1/4:ℝ))) 2) hx.le
  unfold tallDensityLogModulus
  refine h.trans_eq ?_
  rw [div_pow,← Real.rpow_mul_natCast hA.le,show (1/4:ℝ)*↑(2:ℕ)=1/2 by norm_num,
    ← Real.sqrt_eq_rpow,Real.sqrt_div (by norm_num : 0 ≤ (100:ℝ)),
    show Real.sqrt 100 = (10:ℝ) by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num]
  have hS := Real.sq_sqrt hx.le
  field_simp [ne_of_gt (Real.sqrt_pos_of_pos hx)]
  nlinarith only [hS]

theorem tallDensity_log20_le_modulus {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 8) :
    x*(Real.log (20/x))^2 ≤ tallDensityLogModulus x := by
  rcases hx.eq_or_lt with h₀ | hx
  · simp [← h₀,tallDensityLogModulus]
  have hN : 0 ≤ Real.log (20/x) := Real.log_nonneg
    ((le_div_iff₀ hx).mpr (by linarith only [hx']))
  have h := Real.log_le_log (div_pos (by norm_num : 0 < (20:ℝ)) hx)
    (div_le_div_of_nonneg_right (by norm_num : (20:ℝ)≤100) hx.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN h _) hx.le

end
end AggarwalHuang
