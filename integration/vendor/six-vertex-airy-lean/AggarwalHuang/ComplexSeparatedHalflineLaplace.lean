import AggarwalHuang.ComplexCrossHalflineLaplace

/-!
# Complex Laplace integration at two different physical thresholds

The upper and lower half-line shifts are independent. Both integrations
are absolutely convergent under the original opposite real-part signs.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem integrable_exp_separated_halfline {t : ℝ} (ht : 0 < t) (a b : ℝ) {A B : ℂ}
    (hA : 0 < A.re) (hB : B.re < 0) :
    Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-((p.1-a:ℝ):ℂ)*A/(t:ℂ)-((p.2-b:ℝ):ℂ)*B/(t:ℂ)))
      ((volume.restrict (Ioi a)).prod (volume.restrict (Iic b))) := by
  have h := (integrableOn_exp_complex_shift_Ioi ht a hA).mul_prod
    (integrableOn_exp_complex_shift_Iic ht b hB)
  convert h using 1
  ext p
  rw [←Complex.exp_add]
  congr 1
  ring

theorem integral_exp_separated_halfline {t : ℝ} (ht : 0 < t) (a b : ℝ) {A B : ℂ}
    (hA : 0 < A.re) (hB : B.re < 0) :
    (∫ p : ℝ × ℝ,
      Complex.exp (-((p.1-a:ℝ):ℂ)*A/(t:ℂ)-((p.2-b:ℝ):ℂ)*B/(t:ℂ))
        ∂((volume.restrict (Ioi a)).prod (volume.restrict (Iic b))))= -(t:ℂ)^2/(A*B) := by
  have hEq (p : ℝ × ℝ) :
      Complex.exp (-((p.1-a:ℝ):ℂ)*A/(t:ℂ)-((p.2-b:ℝ):ℂ)*B/(t:ℂ))=
      Complex.exp (-((p.1-a:ℝ):ℂ)*A/(t:ℂ))*Complex.exp (-((p.2-b:ℝ):ℂ)*B/(t:ℂ)) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  simp_rw [hEq]
  rw [integral_prod_mul
    (fun y : ℝ => Complex.exp (-((y-a:ℝ):ℂ)*A/(t:ℂ)))
    (fun z : ℝ => Complex.exp (-((z-b:ℝ):ℂ)*B/(t:ℂ))),
    integral_exp_complex_shift_Ioi ht a hA,
    integral_exp_complex_shift_Iic ht b hB,div_mul_div_comm]
  congr 1
  ring

end
end AggarwalHuang
