import AggarwalHuang.GaussianPoleStripNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The native reflected-core Gaussian kernel equals the conjugate reflected-far kernel -/
namespace AggarwalHuang
open Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

def gaussianCoreReflectedPoleProduct (F : ℂ → ℂ) (X V Z W : ℝ → ℂ)
    (τ : ℝ × ℝ → ℂ) (e : Bool) (p : ℝ × ℝ) : ℂ :=
  poleStripReflection e (τ p*V p.1)*W p.2*
    (F (poleStripReflection e (X p.1))/F (Z p.2))/
      (Z p.2-poleStripReflection e (X p.1))^2

theorem gaussianCoreReflectedPoleProduct_eq (F : ℂ → ℂ) (hF : ∀ z,F (conj z)=conj (F z))
    (X V Z W : ℝ → ℂ) (τ : ℝ × ℝ → ℂ) (e : Bool) (p : ℝ × ℝ) :
    gaussianCoreReflectedPoleProduct F X V Z W τ e p=
      poleStripReflection e (gaussianPoleStripKernel F X V Z W τ e p) := by
  cases e
  · simp only [gaussianCoreReflectedPoleProduct,gaussianPoleStripKernel,poleStripReflection,Bool.false_eq_true,↓reduceIte]
    rw [show (Z p.2-X p.1)^2=(X p.1-Z p.2)^2 by ring]
  · simp only [gaussianCoreReflectedPoleProduct,gaussianPoleStripKernel,poleStripReflection,↓reduceIte]
    simp only [map_div₀,map_mul,map_pow,map_sub,Complex.conj_conj,hF]
    rw [show (Z p.2-conj (X p.1))^2=(conj (X p.1)-Z p.2)^2 by ring]

theorem gaussianCoreReflectedPoleProduct_integrable_integral_norm_le
    (F : ℂ → ℂ) (hF : ∀ z,F (conj z)=conj (F z))
    (X V Z W : ℝ → ℂ) (τ : ℝ × ℝ → ℂ) (e : Bool)
    (μ : Measure (ℝ × ℝ)) {B : ℝ}
    (hI : Integrable (gaussianPoleStripKernel F X V Z W τ e) μ)
    (hB : (∫ p,‖gaussianPoleStripKernel F X V Z W τ e p‖ ∂μ) ≤ B) :
    Integrable (gaussianCoreReflectedPoleProduct F X V Z W τ e) μ ∧
      (∫ p,‖gaussianCoreReflectedPoleProduct F X V Z W τ e p‖ ∂μ) ≤ B := by
  have hEq : gaussianCoreReflectedPoleProduct F X V Z W τ e=
      fun p => poleStripReflection e (gaussianPoleStripKernel F X V Z W τ e p) :=
    funext (gaussianCoreReflectedPoleProduct_eq F hF X V Z W τ e)
  rw [hEq]
  cases e
  · exact ⟨hI,hB⟩
  · refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hI,?_⟩
    simpa only [poleStripReflection,↓reduceIte,Complex.norm_conj] using hB

end
end AggarwalHuang
