import AggarwalHuang.RandomEmpiricalConvolutionProfile
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise identification of the empirical convolution profile

The concrete random profile and the actual convolution density define
the same measure. Their continuity and nonnegativity upgrade the
almost-everywhere density identity to equality at every spatial point.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped NNReal

noncomputable section

theorem randomEmpiricalConvolutionProfile_eq_density
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) (z : ℝ) :
    randomEmpiricalConvolutionProfile A hM hτ ω z=
      semicircleConvolutionDensity (M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hM) hτ z := by
  let μ := M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ)
  have hμ : μ ≠ 0 := smul_dysonEmpiricalLaw_ne_zero (A ω) hM
  let f := randomEmpiricalConvolutionProfile A hM hτ ω
  let g := semicircleConvolutionDensity μ hμ hτ
  have hf : Continuous f := continuous_randomEmpiricalConvolutionProfile A hM hτ ω
  have hg : Continuous g := continuous_semicircleConvolutionDensity μ hμ hτ
  have hMeasure : volume.withDensity (fun x => ENNReal.ofReal (f x))=
      volume.withDensity (fun x => ENNReal.ofReal (g x)) :=
    randomEmpiricalConvolutionProfile_measure_eq A hM hτ ω
  have hAE := (withDensity_eq_iff_of_sigmaFinite
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).mp hMeasure
  have hReal : f =ᵐ[volume] g := hAE.mono fun x hx =>
    (ENNReal.ofReal_eq_ofReal_iff (randomEmpiricalConvolutionProfile_nonneg A hM hτ ω x)
      (semicircleConvolutionDensity_nonneg μ hμ hτ x)).mp hx
  exact congrFun (Measure.eq_of_ae_eq hReal hf hg) z

end
end AggarwalHuang
