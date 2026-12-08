import AggarwalHuang.DysonArcCountIntegrability
import AggarwalHuang.DysonArcRealSection
import AggarwalHuang.IntervalIntegralClosedEndpointBound
import AggarwalHuang.VerticalGraphPole

/-!
# Closing the endpoints of finite native count bounds

Compact native kernel integrability is derived from actual source and
pole avoidance. Real Fubini then permits the proved bounds on strict
height subintervals to pass to both closed endpoints.
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

theorem abs_re_native_count_le_of_strict_height_subinterval_bounds
    (G : VerticalGraph) {a b c d C : ℝ} (hab : a < b) (hcd : c ≤ d)
    (U : DysonContourArc c d) {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (hNodes : ∀ r ∈ Icc c d,∀ i,U.path r ≠ (x i:ℂ))
    (hAvoid : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,G.path q ≠ U.path r)
    (hBound : ∀ l r : ℝ,a < l → l ≤ r → r < b →
      |(U.integral (fun z => (G.arc l r).integral (fun w =>
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹*
          deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) w/(w-z)))).re| ≤ C) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    |(U.integral (fun z => (G.arc a b).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re| ≤ C := by
  intro F
  let K (p : ℂ × ℂ) := (F p.2)⁻¹*deriv F p.1/(p.1-p.2)
  let f (q : ℝ) := ∫ r in c..d,(U.velocity r*G.velocity q*K (G.path q,U.path r)).re
  have hI := (G.arc a b).integrable_dysonCount_product_of_avoiding hab.le hcd U x t E hNodes hAvoid
  have hInt : IntervalIntegrable f volume a b :=
    (G.arc a b).intervalIntegrable_re_outer_sections hab.le hcd U K hI
  have hEq : (U.integral (fun z => (G.arc a b).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re=
      ∫ q in a..b,f q :=
    (G.arc a b).re_integral_integral_eq_swap hab.le hcd U K hI
  rw [hEq]
  apply abs_integral_le_of_strict_subinterval_bounds hab hInt
  intro l r hl hlr hr
  have hAvoidSub (q : ℝ) (hq : q ∈ Icc l r) (s : ℝ) (hs : s ∈ Icc c d) : G.path q ≠ U.path s :=
    hAvoid q ⟨hl.le.trans hq.1,hq.2.trans hr.le⟩ s hs
  have hISub := (G.arc l r).integrable_dysonCount_product_of_avoiding hlr hcd U x t E hNodes hAvoidSub
  have hEqSub : (U.integral (fun z => (G.arc l r).integral (fun w => (F z)⁻¹*deriv F w/(w-z)))).re=
      ∫ q in l..r,f q :=
    (G.arc l r).re_integral_integral_eq_swap hlr hcd U K hISub
  rw [←hEqSub]
  exact hBound l r hl hlr hr

end
end AggarwalHuang
