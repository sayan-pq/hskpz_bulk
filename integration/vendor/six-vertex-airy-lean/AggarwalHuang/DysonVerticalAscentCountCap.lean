import AggarwalHuang.DysonVerticalAscentCap
import AggarwalHuang.VerticalContourIntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Count numerators on the actual ascent caps
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 600000

theorem integrable_deriv_gaussianInverseHeat_vertical (p : Polynomial ℂ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) :
    Integrable (fun y : ℝ => deriv (gaussianInverseHeatIntegrand p t E) (verticalLinePoint c y)) := by
  rw [deriv_gaussianInverseHeatIntegrand_eq p ht E]
  exact integrable_gaussianInverseHeatIntegrand_vertical (gaussianInverseHeatDerivativePolynomial p t E) ht E c

theorem dyson_native_vertical_cap_integral_mul_const {n : ℕ} (x : Fin n → ℝ)
    (t E U h : ℝ) (w B : ℂ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ((VerticalGraph.vertical U).arc 0 h).integral (fun z => (F z)⁻¹*B/(w-z))=
      B*((VerticalGraph.vertical U).arc 0 h).integral (fun z => (F z)⁻¹/(w-z)) := by
  intro F
  unfold DysonContourArc.integral
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem tendsto_dyson_native_vertical_ascent_count_cap_zero {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ)) (w : ℂ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Tendsto (fun q => ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
      (fun z => (F z)⁻¹*deriv F w/(w-z))) atTop (𝓝 0) := by
  intro F
  have h := (tendsto_dyson_native_vertical_ascent_cap_zero x ht E A hSource offset Z hUpper hPhase w).const_mul
    (deriv F w)
  have hEq (q : Ioi (0:ℝ)) :
      ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
        (fun z => (F z)⁻¹*deriv F w/(w-z))=
      deriv F w*((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
        (fun z => (F z)⁻¹/(w-z)) :=
    dyson_native_vertical_cap_integral_mul_const x t E (Z q).re (Z q).im w (deriv F w)
  simp_rw [hEq]
  simpa only [mul_zero] using h

end

end AggarwalHuang
