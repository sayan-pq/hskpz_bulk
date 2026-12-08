import AggarwalHuang.DysonClosedHeightCountBound
import AggarwalHuang.DysonReflectedCountRectangle

/-! # Exact four-piece assembly of the finite full descent count integral -/

namespace AggarwalHuang

open Set Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem abs_re_full_descent_count_le_of_four_height_bounds
    (G : VerticalGraph) {v R c d C D : ℝ} (hv : 0 < v) (hR : v < R) (hcd : c ≤ d)
    (U : DysonContourArc c d) {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (hPath : ∀ y : ℝ,G.path (-y)=conj (G.path y))
    (hVel : ∀ y : ℝ,0 < y → G.velocity (-y)= -conj (G.velocity y))
    (hNodes : ∀ r ∈ Icc c d,∀ i,U.path r ≠ (x i:ℂ))
    (hAvoid : ∀ q ∈ Icc (-R) R,∀ r ∈ Icc c d,G.path q ≠ U.path r)
    (hLow : |(U.integral (fun z => (G.arc 0 v).integral (fun w =>
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹*
        deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) w/(w-z)))).re| ≤ C)
    (hHigh : |(U.integral (fun z => (G.arc v R).integral (fun w =>
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹*
        deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) w/(w-z)))).re| ≤ C)
    (hLowCross : |(U.conjugate.integral (fun z => (G.arc 0 v).integral (fun w =>
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹*
        deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) w/(w-z)))).re| ≤ D)
    (hHighCross : |(U.conjugate.integral (fun z => (G.arc v R).integral (fun w =>
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹*
        deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) w/(w-z)))).re| ≤ D) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    |(U.integral (fun z => (G.arc (-R) R).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤
      2*C+2*D := by
  intro F
  let K (p : ℂ × ℂ) := (F p.2)⁻¹*deriv F p.1/(p.1-p.2)
  let f (q : ℝ) := ∫ r in c..d,(U.velocity r*G.velocity q*K (G.path q,U.path r)).re
  have hRPos : 0 < R := hv.trans hR
  have hRR : -R ≤ R := by linarith only [hRPos]
  have hI := (G.arc (-R) R).integrable_dysonCount_product_of_avoiding hRR hcd U x t E hNodes hAvoid
  have hInt : IntervalIntegrable f volume (-R) R :=
    (G.arc (-R) R).intervalIntegrable_re_outer_sections hRR hcd U K hI
  have hEq (l r : ℝ) (hlr : l ≤ r) (hL : -R ≤ l) (hU : r ≤ R) :
      (U.integral (fun z => (G.arc l r).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re=
        ∫ q in l..r,f q := by
    have hAS (q : ℝ) (hq : q ∈ Icc l r) (s : ℝ) (hs : s ∈ Icc c d) : G.path q ≠ U.path s :=
      hAvoid q ⟨hL.trans hq.1,hq.2.trans hU⟩ s hs
    have hIS := (G.arc l r).integrable_dysonCount_product_of_avoiding hlr hcd U x t E hNodes hAS
    exact (G.arc l r).re_integral_integral_eq_swap hlr hcd U K hIS
  have hSubInt (l r : ℝ) (hlr : l ≤ r) (hL : -R ≤ l) (hU : r ≤ R) : IntervalIntegrable f volume l r :=
    hInt.mono_set (by
      rw [uIcc_of_le hlr,uIcc_of_le hRR]
      exact Icc_subset_Icc hL hU)
  have hZeroL : -R ≤ (0:ℝ) := neg_nonpos.mpr hRPos.le
  have hNegVL : -R ≤ -v := neg_le_neg hR.le
  have hVLeR := hR.le
  have hF1 : |∫ q in -R..-v,f q| ≤ D := by
    rw [←hEq (-R) (-v) hNegVL le_rfl (by linarith only [hv,hRPos])]
    exact (abs_re_reflected_native_count_eq hPath hVel hv.le hVLeR U x t E).trans_le hHighCross
  have hF2 : |∫ q in -v..0,f q| ≤ D := by
    rw [←hEq (-v) 0 (neg_nonpos.mpr hv.le) hNegVL hRPos.le]
    have hReflection := abs_re_reflected_native_count_eq (a := (0:ℝ)) (b := v) hPath hVel
      (by norm_num : (0:ℝ)≤0) hv.le U x t E
    change |(U.integral (fun z => (G.arc (-v) (-(0:ℝ))).integral
      (fun w => (F z)⁻¹*deriv F w/(w-z)))).re|=
      |(U.conjugate.integral (fun z => (G.arc 0 v).integral
        (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| at hReflection
    have hZero (g : ℂ → ℂ) : (G.arc (-v) (-(0:ℝ))).integral g=(G.arc (-v) 0).integral g := by
      change (∫ q in -v..-(0:ℝ),G.velocity q*g (G.path q))=(∫ q in -v..0,G.velocity q*g (G.path q))
      rw [neg_zero]
    have hFun : (fun z => (G.arc (-v) (-(0:ℝ))).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))=
        (fun z => (G.arc (-v) 0).integral (fun w => (F z)⁻¹*deriv F w/(w-z))) :=
      funext fun z => hZero (fun w => (F z)⁻¹*deriv F w/(w-z))
    rw [hFun] at hReflection
    exact hReflection.trans_le hLowCross
  have hF3 : |∫ q in (0:ℝ)..v,f q| ≤ C := by
    rw [←hEq 0 v hv.le hZeroL hVLeR]
    exact hLow
  have hF4 : |∫ q in v..R,f q| ≤ C := by
    rw [←hEq v R hVLeR (by linarith only [hv,hRPos]) le_rfl]
    exact hHigh
  rw [hEq (-R) R hRR le_rfl le_rfl,
    ←intervalIntegral.integral_add_adjacent_intervals
      (hSubInt (-R) 0 hZeroL le_rfl hRPos.le) (hSubInt 0 R hRPos.le hZeroL le_rfl),
    ←intervalIntegral.integral_add_adjacent_intervals
      (hSubInt (-R) (-v) hNegVL le_rfl (by linarith only [hv,hRPos]))
      (hSubInt (-v) 0 (neg_nonpos.mpr hv.le) hNegVL hRPos.le),
    ←intervalIntegral.integral_add_adjacent_intervals
      (hSubInt 0 v hv.le hZeroL hVLeR) (hSubInt v R hVLeR (by linarith only [hv,hRPos]) le_rfl)]
  have hAbs := (abs_add_le
    ((∫ q in -R..-v,f q)+(∫ q in -v..0,f q))
    ((∫ q in (0:ℝ)..v,f q)+(∫ q in v..R,f q))).trans
      (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  linarith only [hAbs,hF1,hF2,hF3,hF4]

end
end AggarwalHuang
