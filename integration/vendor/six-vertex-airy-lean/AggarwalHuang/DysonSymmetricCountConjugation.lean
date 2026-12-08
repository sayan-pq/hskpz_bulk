import AggarwalHuang.DysonReflectedCountRectangle

/-! # Symmetric full descent intervals exchange conjugate outer count arcs -/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem VerticalGraph.integral_reflected_eq_all {γ : VerticalGraph}
    (hPath : ∀ y : ℝ,γ.path (-y)=conj (γ.path y))
    (hVel : ∀ y : ℝ,0 < y → γ.velocity (-y)= -conj (γ.velocity y))
    {a b : ℝ} (f : ℂ → ℂ) :
    (γ.arc (-b) (-a)).integral f=
      -conj ((γ.arc a b).integral (fun z => conj (f (conj z)))) := by
  have hVA (y : ℝ) (hy : y ≠ 0) : γ.velocity (-y)= -conj (γ.velocity y) := by
    by_cases hY : 0 < y
    · exact hVel y hY
    · have hYN : y < 0 := lt_of_le_of_ne (le_of_not_gt hY) hy
      have h := congrArg (fun z : ℂ => -conj z) (hVel (-y) (neg_pos.mpr hYN))
      simpa only [neg_neg,map_neg,Complex.conj_conj] using h.symm
  change (∫ y in -b..-a,γ.velocity y*f (γ.path y))=
    -conj (∫ y in a..b,γ.velocity y*conj (f (conj (γ.path y))))
  calc
    _ = ∫ y in a..b,γ.velocity (-y)*f (γ.path (-y)) :=
      (intervalIntegral.integral_comp_neg (fun y : ℝ => γ.velocity y*f (γ.path y))).symm
    _ = ∫ y in a..b,-conj (γ.velocity y*conj (f (conj (γ.path y)))) := by
      apply intervalIntegral.integral_congr_ae
      have hNotZero : ∀ᵐ y : ℝ ∂volume,y ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hNotZero] with y hy _
      rw [hPath,hVA y hy,map_mul,Complex.conj_conj]
      ring
    _ = _ := by rw [intervalIntegral.integral_neg,intervalIntegral_conj_native]

set_option maxHeartbeats 500000 in
theorem abs_re_symmetric_descent_count_conjugate_eq {γ : VerticalGraph}
    (hPath : ∀ y : ℝ,γ.path (-y)=conj (γ.path y))
    (hVel : ∀ y : ℝ,0 < y → γ.velocity (-y)= -conj (γ.velocity y))
    {R c d : ℝ} (U : DysonContourArc c d)
    {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    |(U.integral (fun z => (γ.arc (-R) R).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re|=
      |(U.conjugate.integral (fun z => (γ.arc (-R) R).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| := by
  intro F
  let K (w z : ℂ) := (F z)⁻¹*deriv F w/(w-z)
  have hKernel (w z : ℂ) : conj (K (conj w) z)=K w (conj z) := by
    have hK := dyson_gaussian_countKernel_conj x t E w (conj z)
    dsimp only at hK
    rw [Complex.conj_conj] at hK
    rw [show K (conj w) z=conj (K w (conj z)) from hK,Complex.conj_conj]
  have hInner (z : ℂ) : (γ.arc (-R) R).integral (fun w => K w z)=
      -conj ((γ.arc (-R) R).integral (fun w => K w (conj z))) := by
    have h := γ.integral_reflected_eq_all (a := -R) (b := R) hPath hVel (fun w => K w z)
    have hNormalize (g : ℂ → ℂ) : (γ.arc (-R) (- -R)).integral g=(γ.arc (-R) R).integral g := by
      change (∫ q in -R..- -R,γ.velocity q*g (γ.path q))=(∫ q in -R..R,γ.velocity q*g (γ.path q))
      rw [neg_neg]
    rw [hNormalize] at h
    rw [h]
    have hEq : (fun w => conj (K (conj w) z)) = fun w => K w (conj z) :=
      funext fun w => hKernel w z
    exact congrArg (fun g => -conj ((γ.arc (-R) R).integral g)) hEq
  have hDouble : U.integral (fun z => (γ.arc (-R) R).integral (fun w => K w z))=
      -conj (U.conjugate.integral (fun z => (γ.arc (-R) R).integral (fun w => K w z))) := by
    have hEq : (fun z => (γ.arc (-R) R).integral (fun w => K w z))=
        (fun z => -conj ((γ.arc (-R) R).integral (fun w => K w (conj z)))) := funext hInner
    calc
      _ = U.integral (fun z => -conj ((γ.arc (-R) R).integral (fun w => K w (conj z)))) :=
        congrArg U.integral hEq
      _ = _ := by
        rw [U.integral_conjugate_eq,Complex.conj_conj]
        unfold DysonContourArc.integral
        simp_rw [mul_neg]
        rw [intervalIntegral.integral_neg]
  change |(U.integral (fun z => (γ.arc (-R) R).integral (fun w => K w z))).re|=_
  rw [hDouble,Complex.neg_re,Complex.conj_re,abs_neg]

end
end AggarwalHuang
