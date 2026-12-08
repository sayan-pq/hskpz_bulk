import AggarwalHuang.DysonNativeEnclosingTransfer
import AggarwalHuang.VerticalGraphPole
import AggarwalHuang.DysonGraphCutLogDerivative

/-! # Exact reflection of the negative-height count rectangles -/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem VerticalGraph.integral_reflected_eq {γ : VerticalGraph}
    (hPath : ∀ y : ℝ,γ.path (-y)=conj (γ.path y))
    (hVel : ∀ y : ℝ,0 < y → γ.velocity (-y)= -conj (γ.velocity y))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℂ → ℂ) :
    (γ.arc (-b) (-a)).integral f=
      -conj ((γ.arc a b).integral (fun z => conj (f (conj z)))) := by
  change (∫ y in -b..-a,γ.velocity y*f (γ.path y))=
    -conj (∫ y in a..b,γ.velocity y*conj (f (conj (γ.path y))))
  calc
    _ = ∫ y in a..b,γ.velocity (-y)*f (γ.path (-y)) :=
      (intervalIntegral.integral_comp_neg (fun y : ℝ => γ.velocity y*f (γ.path y))).symm
    _ = ∫ y in a..b,-conj (γ.velocity y*conj (f (conj (γ.path y)))) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with y hy
      rw [uIoc_of_le hab] at hy
      rw [hPath,hVel y (ha.trans_lt hy.1),map_mul,Complex.conj_conj]
      ring
    _ = _ := by rw [intervalIntegral.integral_neg,intervalIntegral_conj_native]

theorem reflected_native_count_double_integral_eq {γ : VerticalGraph}
    (hPath : ∀ y : ℝ,γ.path (-y)=conj (γ.path y))
    (hVel : ∀ y : ℝ,0 < y → γ.velocity (-y)= -conj (γ.velocity y))
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (U : DysonContourArc c d)
    (K : ℂ → ℂ → ℂ) (hConj : ∀ w z,K (conj w) (conj z)=conj (K w z)) :
    U.integral (fun z => (γ.arc (-b) (-a)).integral (fun w => K w z))=
      -conj (U.conjugate.integral (fun z => (γ.arc a b).integral (fun w => K w z))) := by
  have hInner (z : ℂ) : (γ.arc (-b) (-a)).integral (fun w => K w z)=
      -conj ((γ.arc a b).integral (fun w => K w (conj z))) := by
    rw [γ.integral_reflected_eq hPath hVel ha hab]
    congr 2
    congr 1
    funext w
    have h := hConj w (conj z)
    rw [Complex.conj_conj] at h
    rw [h,Complex.conj_conj]
  simp_rw [hInner]
  rw [U.integral_conjugate_eq,Complex.conj_conj]
  unfold DysonContourArc.integral
  simp_rw [mul_neg]
  rw [intervalIntegral.integral_neg]

theorem dyson_gaussian_countKernel_conj {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (w z : ℂ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    (F (conj z))⁻¹*deriv F (conj w)/(conj w-conj z)=
      conj ((F z)⁻¹*deriv F w/(w-z)) := by
  intro F
  dsimp only [F]
  rw [gaussianInverseHeatIntegrand_dyson_conj,
    deriv_gaussianInverseHeatIntegrand_dyson_conj_all]
  simp only [map_div₀,map_mul,map_inv₀,map_sub]

theorem abs_re_reflected_native_count_eq {γ : VerticalGraph}
    (hPath : ∀ y : ℝ,γ.path (-y)=conj (γ.path y))
    (hVel : ∀ y : ℝ,0 < y → γ.velocity (-y)= -conj (γ.velocity y))
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (U : DysonContourArc c d)
    {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    |(U.integral (fun z => (γ.arc (-b) (-a)).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re|=
      |(U.conjugate.integral (fun z => (γ.arc a b).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| := by
  intro F
  rw [reflected_native_count_double_integral_eq hPath hVel ha hab U _
    (dyson_gaussian_countKernel_conj x t E),Complex.neg_re,Complex.conj_re,abs_neg]

end
end AggarwalHuang
