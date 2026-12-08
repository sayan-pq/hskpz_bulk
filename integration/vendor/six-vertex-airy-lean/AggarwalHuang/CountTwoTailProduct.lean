import AggarwalHuang.CountTwoTailLogBound
import Mathlib.Probability.Moments.Basic

/-!
# A mean-independent product bound for opposite count tails
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory

noncomputable section

/-- A Poisson exponential-moment bound implies the two-tail product
inequality used for count concentration about a deterministic median. -/
theorem count_two_tail_product_of_poisson_mgf
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (m : ℝ)
    (hInt : ∀ θ : ℝ,Integrable (fun ω => Real.exp (θ*X ω)) P)
    (hMgf : ∀ θ : ℝ,mgf X P θ ≤ Real.exp (m*(Real.exp θ-1)))
    {a b B : ℝ} (hA : 0 ≤ a) (hAB : a ≤ b) (hB : b ≤ B) (hBp : 0 < B) :
    P.real {ω | X ω ≤ a}*P.real {ω | b ≤ X ω} ≤
      Real.exp (-(b-a)^2/(4*B)) := by
  let p := (b-a)/(2*B)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hAB) (by positivity)
  have hp' : p ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*B)).mpr
    linarith only [hA,hB]
  have hm : 0 < 1-p := by linarith only [hp']
  have hplus : 0 < 1+p := by positivity
  have hTm : Real.log (1-p) ≤ 0 := Real.log_nonpos hm.le (by linarith only [hp])
  have hTp : 0 ≤ Real.log (1+p) := Real.log_nonneg (by linarith only [hp])
  have hLow := (measure_le_le_exp_mul_mgf (X := X) (μ := P)
    (t := Real.log (1-p)) a hTm (hInt _)).trans
      (mul_le_mul_of_nonneg_left (hMgf _) (Real.exp_nonneg _))
  have hHigh := (measure_ge_le_exp_mul_mgf (X := X) (μ := P)
    (t := Real.log (1+p)) b hTp (hInt _)).trans
      (mul_le_mul_of_nonneg_left (hMgf _) (Real.exp_nonneg _))
  rw [Real.exp_log hm] at hLow
  rw [Real.exp_log hplus] at hHigh
  have hProduct := mul_le_mul hLow hHigh (measureReal_nonneg : 0 ≤ P.real {ω | b ≤ X ω})
    (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hEq : Real.exp (-(Real.log (1-p))*a)*Real.exp (m*((1-p)-1))*
      (Real.exp (-(Real.log (1+p))*b)*Real.exp (m*((1+p)-1))) =
      Real.exp (-a*Real.log (1-p)-b*Real.log (1+p)) := by
    repeat rw [← Real.exp_add]
    congr 1
    ring
  rw [hEq] at hProduct
  exact hProduct.trans (Real.exp_le_exp.mpr (count_two_tail_log_exponent hA hAB hB hBp))

end
end AggarwalHuang
