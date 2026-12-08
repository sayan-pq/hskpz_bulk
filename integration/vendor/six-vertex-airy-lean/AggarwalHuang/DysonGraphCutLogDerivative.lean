import AggarwalHuang.ContinuousZeroCut
import AggarwalHuang.DysonAscentGraphCrossingSign
import AggarwalHuang.DysonMorseComplementCountCancellation
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The cut logarithmic derivative in the exact count residue
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

def dysonGraphCutLogDerivative {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (γ : VerticalGraph) (z : ℂ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  if (γ.path z.im).re < z.re then (F z)⁻¹*deriv F z else 0

theorem deriv_gaussianInverseHeatIntegrand_dyson_conj_all {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (w : ℂ) :
    deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) (conj w)=
      conj (deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) w) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hFun : conj ∘ F ∘ conj=F := by
    funext z
    simpa only [Function.comp_apply,Complex.conj_conj] using
      congrArg conj (gaussianInverseHeatIntegrand_dyson_conj x t E z)
  have h := ((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w).hasDerivAt).conj_conj
  rw [hFun] at h
  exact h.deriv

theorem dysonGraphCutLogDerivative_conj {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (γ : VerticalGraph) (hEven : ∀ y : ℝ,(γ.path (-y)).re=(γ.path y).re) (z : ℂ) :
    dysonGraphCutLogDerivative x t E γ (conj z)=conj (dysonGraphCutLogDerivative x t E γ z) := by
  unfold dysonGraphCutLogDerivative
  simp only [Complex.conj_re,Complex.conj_im,hEven,gaussianInverseHeatIntegrand_dyson_conj,
    deriv_gaussianInverseHeatIntegrand_dyson_conj_all]
  split_ifs <;> simp only [map_mul,map_inv₀,map_zero]

theorem continuousAt_dysonGraphCutLogDerivative_of_boundary_zero {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (γ : VerticalGraph) (z : ℂ)
    (hF : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z ≠ 0)
    (hBoundary : (γ.path z.im).re=z.re →
      deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) z=0) :
    ContinuousAt (dysonGraphCutLogDerivative x t E γ) z := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let D (w : ℂ) := w.re-(γ.path w.im).re
  have hCont : ContinuousAt (fun w : ℂ => (F w)⁻¹*deriv F w) z :=
    ((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E).continuous.continuousAt.inv₀ hF).mul
      (continuous_gaussianInverseHeatIntegrand_deriv (dysonStartingPolynomial x) t E).continuousAt
  have hD : Continuous D := Complex.continuous_re.sub
    (Complex.continuous_re.comp (γ.continuous_path.comp Complex.continuous_im))
  have hZero : D z=0 → (F z)⁻¹*deriv F z=0 := by
    intro he
    rw [hBoundary (sub_eq_zero.mp he).symm,mul_zero]
  unfold dysonGraphCutLogDerivative
  simpa only [F,D,sub_pos] using
    continuousAt_positive_cut_of_boundary_zero hCont hD.continuousAt hZero

theorem deriv_gaussianInverseHeat_dyson_saddle_zero {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) :
    deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v))
      (stieltjesSpectralPoint u v)=0 := by
  have hs : 0 < (stieltjesSpectralPoint u v).im := by simpa only [stieltjesSpectralPoint_im] using hv
  rw [deriv_gaussianInverseHeat_eq_mul_deriv_phase_upper x ht (dysonGraphEdge t x u v) hs,
    (deriv_finiteDysonPhase_eq_zero_iff_eq_saddle x ht hv hMass hs).mpr rfl,mul_zero]

end

end AggarwalHuang
