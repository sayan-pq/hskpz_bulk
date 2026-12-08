import AggarwalHuang.StieltjesConvolutionTransform
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Positivity of the horizontal subordination derivative
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem strictMono_re_stieltjesSubordination_horizontal
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (η : ℝ) :
    StrictMono (fun y : ℝ => (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y η)).re) := by
  have he (y : ℝ) :
      (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y η)).re =
        stieltjesSubordinationReal μ hμ hτ (stieltjesSpectralPoint y η) := by
    rw [stieltjesSubordination_eq_closedPoint]
    exact stieltjesSpectralPoint_re _ _
  simp_rw [he,stieltjesSubordinationReal,stieltjesSpectralPoint_im,stieltjesSpectralPoint_re]
  by_cases hη : 0 < η
  · simp only [dif_pos hη]
    exact (stieltjesInteriorOrderIso μ hμ hτ hη).symm.strictMono
  · simp only [dif_neg hη]
    exact (stieltjesBoundaryOrderIso μ hμ hτ).symm.strictMono

theorem hasDerivAt_stieltjesSubordination_horizontal
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ} (hτ : 0 < τ)
    (hη : 0 < η) (y : ℝ) :
    HasDerivAt (fun r : ℝ => stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint r η))
      (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
        (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y η)))⁻¹ y := by
  have hZ : HasDerivAt (fun r : ℝ => stieltjesSpectralPoint r η) (1:ℂ) y := by
    exact (hasDerivAt_id y).ofReal_comp.add_const ((η:ℂ)*Complex.I)
  have h := (hasDerivAt_stieltjesSubordination μ hμ hτ
    (z := stieltjesSpectralPoint y η) (by simpa using hη)).scomp y hZ
  simpa only [Function.comp_def,smul_eq_mul,one_mul] using h

theorem re_stieltjesSubordination_derivative_nonneg
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ} (hτ : 0 < τ)
    (hη : 0 < η) (y : ℝ) :
    0 ≤ ((1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
      (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y η)))⁻¹).re := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_stieltjesSubordination_horizontal μ hμ hτ hη y)
  exact h.nonneg_of_monotone (strictMono_re_stieltjesSubordination_horizontal μ hμ hτ η).monotone

end
end AggarwalHuang
