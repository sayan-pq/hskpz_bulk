module

public import HalfSpaceKPZ.Polymer.HermiteAiryApproximation

/-! # Fixed-rank Gaussian control of the Mehler propagation -/

noncomputable section

public section

open Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The real Gaussian form of the conjugated Mehler kernel. -/
theorem symmetricMehlerKernel_eq_gaussian {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    let r := exp (-h)
    let v := 1-r^2
    symmetricMehlerKernel h x y =
      (√(2*Real.pi*v))⁻¹ * exp (-((1-r)^2*(x^2+y^2)+2*r*(x-y)^2)/(4*v)) := by
  intro r v
  have hr : 0 < r := exp_pos _
  have hr₁ : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hv : 0 < v := by
    dsimp [v]
    nlinarith only [mul_pos (sub_pos.mpr hr₁) (show 0 < 1+r by positivity)]
  have h₂ : heatKernel 1 x / heatKernel 1 y = exp ((y^2-x^2)/2) := by
    simp only [heatKernel_apply, NNReal.coe_one, mul_one]
    rw [mul_div_mul_left _ _ (inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'), ← exp_sub]
    congr 1
    ring
  have hRoot : √(heatKernel 1 x / heatKernel 1 y) = exp ((y^2-x^2)/4) := by
    rw [h₂, ← sqrt_sq (exp_pos ((y^2-x^2)/4)).le, ← exp_natCast_mul]
    congr 2
    ring
  unfold symmetricMehlerKernel
  rw [hRoot]
  change exp ((y^2-x^2)/4) * heatKernel v.toNNReal (y-r*x) = _
  simp only [heatKernel_apply, Real.coe_toNNReal _ hv.le]
  rw [mul_left_comm, ← exp_add]
  congr 2
  dsimp only [v]
  field_simp [show 1-r^2 ≠ 0 from hv.ne']
  ring

/-- Each positive-time Mehler propagator admits a Gaussian product bound
with integrable decay in both variables. -/
theorem symmetricMehlerKernel_gaussian_bound {h : ℝ} (hh : 0 < h) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x y,
      ‖symmetricMehlerKernel h x y‖ ≤ C * exp (-c*x^2) * exp (-c*y^2) := by
  let r := exp (-h)
  let v := 1-r^2
  let C := (√(2*Real.pi*v))⁻¹
  let c := (1-r)^2/(4*v)
  have hr : 0 < r := exp_pos _
  have hr₁ : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hv : 0 < v := by
    dsimp [v]
    nlinarith only [mul_pos (sub_pos.mpr hr₁) (show 0 < 1+r by positivity)]
  have hC : 0 ≤ C := by positivity
  have hc : 0 < c := div_pos (sq_pos_of_pos (sub_pos.mpr hr₁)) (by positivity)
  refine ⟨C,c,hC,hc,?_⟩
  intro x y
  rw [symmetricMehlerKernel_eq_gaussian hh x y]
  change ‖C * exp (-((1-r)^2*(x^2+y^2)+2*r*(x-y)^2)/(4*v))‖ ≤ _
  have heExp : C * exp (-c*x^2) * exp (-c*y^2) =
      C * exp (-c*x^2 + -c*y^2) := by rw [exp_add, mul_assoc]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (exp_pos _).le), heExp]
  apply mul_le_mul_of_nonneg_left _ hC
  apply exp_le_exp.mpr
  have he : -c*x^2 + -c*y^2 = -((1-r)^2*(x^2+y^2))/(4*v) := by
    dsimp [c]
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (by nlinarith only [show 0 ≤ 2*r*(x-y)^2 by positivity]) (by positivity)

private theorem abs_pow_mul_gaussian_le (m : ℕ) (x : ℝ) :
    |x|^m * exp (-x^2/8) ≤ (8:ℝ)^m * (m.factorial:ℝ) * exp (1/8) := by
  let v := (1+x^2)/8
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hAbs : |x| ≤ 8*v := by
    dsimp [v]
    nlinarith only [sq_nonneg (|x|-1/2), sq_abs x]
  have hV : v^m ≤ exp v * (m.factorial : ℝ) :=
    (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp v hv m)
  have hExp : exp (-x^2/8) = exp (-v)*exp (1/8) := by
    rw [← exp_add]
    congr 1
    dsimp [v]
    ring
  calc
    _ ≤ (8*v)^m * exp (-x^2/8) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hAbs _) (exp_pos _).le
    _ = (8:ℝ)^m * v^m * (exp (-v)*exp (1/8)) := by rw [hExp, mul_pow]
    _ ≤ (8:ℝ)^m * (exp v * (m.factorial : ℝ)) * (exp (-v)*exp (1/8)) := by gcongr
    _ = _ := by
      have he : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      calc
        _ = (8:ℝ)^m*(m.factorial:ℝ)*(exp v*exp (-v))*exp (1/8) := by ring
        _ = _ := by rw [he,mul_one]

private theorem polynomial_mul_gaussian_bound (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖P.eval x‖*exp (-x^2/8) ≤ C := by
  let C := ∑ m ∈ Finset.range (P.natDegree+1), ‖P.coeff m‖ * ((8:ℝ)^m*(m.factorial:ℝ)*exp (1/8))
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ by positivity, fun x ↦ ?_⟩
  rw [P.eval_eq_sum_range]
  calc
    _ ≤ (∑ m ∈ Finset.range (P.natDegree+1), ‖P.coeff m*x^m‖)*exp (-x^2/8) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (exp_pos _).le
    _ = ∑ m ∈ Finset.range (P.natDegree+1), ‖P.coeff m‖*(|x|^m*exp (-x^2/8)) := by
      simp only [Finset.sum_mul,norm_mul,norm_pow,Real.norm_eq_abs,mul_assoc]
    _ ≤ C := Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (abs_pow_mul_gaussian_le m x) (norm_nonneg _)

/-- A fixed Hermite mode is bounded by a Gaussian with a weaker exponent. -/
theorem gaussianHermiteFunction_gaussian_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖gaussianHermiteFunction n x‖ ≤ C * exp (-x^2/8) := by
  let A : ℝ := √((√(2*Real.pi))⁻¹) / √(n.factorial:ℝ)
  have hA : 0 ≤ A := by positivity
  obtain ⟨C,hC,hP⟩ := polynomial_mul_gaussian_bound (hermitePolynomial n)
  refine ⟨A*C,mul_nonneg hA hC,fun x ↦ ?_⟩
  have hRoot : √(exp (-x^2/2)) = exp (-x^2/4) := by
    rw [← sqrt_sq (exp_pos (-x^2/4)).le, ← exp_natCast_mul]
    congr 2
    ring
  have hF : gaussianHermiteFunction n x = A*((hermitePolynomial n).eval x*
      (exp (-x^2/8)*exp (-x^2/8))) := by
    simp only [gaussianHermiteFunction,heatKernel_apply,NNReal.coe_one,mul_one]
    rw [sqrt_mul (by positivity), hRoot, ← exp_add, show -x^2/8 + -x^2/8 = -x^2/4 by ring]
    dsimp [A]
    ring
  rw [hF, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs A, abs_of_nonneg hA,
    Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
  calc
    A * (‖(hermitePolynomial n).eval x‖ * (exp (-x^2/8) * exp (-x^2/8))) =
        (A * (‖(hermitePolynomial n).eval x‖ * exp (-x^2/8))) * exp (-x^2/8) := by ring
    _ ≤ (A*C)*exp (-x^2/8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP x) hA) (exp_pos _).le

end HalfSpaceKPZ.Polymer
