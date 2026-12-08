import AggarwalHuang.DysonContourArcs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Imaginary-axis reflection of native contour arcs -/

namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

def DysonContourArc.negConj {a b : ℝ} (U : DysonContourArc a b) : DysonContourArc a b where
  path := fun q => -conj (U.path q)
  velocity := fun q => -conj (U.velocity q)
  continuousOn_path := (Complex.continuous_conj.comp_continuousOn U.continuousOn_path).neg
  hasDerivWithinAt_path := fun q hq => by
    have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt q
      (U.hasDerivWithinAt_path q hq)
    simpa only [Function.comp_def,Pi.neg_apply,Complex.conjCLE_apply] using! h.neg
  intervalIntegrable_velocity := by
    constructor
    · exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        U.intervalIntegrable_velocity.1).neg
    · exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        U.intervalIntegrable_velocity.2).neg

@[simp] theorem DysonContourArc.negConj_path {a b : ℝ} (U : DysonContourArc a b) (q : ℝ) :
    U.negConj.path q = -conj (U.path q) := rfl

@[simp] theorem DysonContourArc.negConj_velocity {a b : ℝ} (U : DysonContourArc a b) (q : ℝ) :
    U.negConj.velocity q = -conj (U.velocity q) := rfl

theorem DysonContourArc.negConj_integrand_eq_conj {a b : ℝ} (U : DysonContourArc a b)
    (f g : ℂ → ℂ) (hReflection : ∀ q ∈ uIcc a b, g (-conj (U.path q)) = -conj (f (U.path q)))
    {q : ℝ} (hq : q ∈ uIcc a b) :
    U.negConj.velocity q*g (U.negConj.path q) = conj (U.velocity q*f (U.path q)) := by
  simp only [U.negConj_velocity,U.negConj_path,hReflection q hq,neg_mul_neg,map_mul]

theorem DysonContourArc.intervalIntegrable_negConj_integrand_iff {a b : ℝ}
    (U : DysonContourArc a b) (f g : ℂ → ℂ)
    (hReflection : ∀ q ∈ uIcc a b, g (-conj (U.path q)) = -conj (f (U.path q))) :
    IntervalIntegrable (fun q => U.negConj.velocity q*g (U.negConj.path q)) volume a b ↔
      IntervalIntegrable (fun q => U.velocity q*f (U.path q)) volume a b := by
  have hConj {h : ℝ → ℂ} (hI : IntervalIntegrable h volume a b) :
      IntervalIntegrable (fun q => conj (h q)) volume a b :=
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hI.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hI.2⟩
  constructor
  · intro hI
    apply (hConj hI).congr
    intro q hq
    dsimp only
    rw [U.negConj_integrand_eq_conj f g hReflection (uIoc_subset_uIcc hq)]
    simp only [map_mul,starRingEnd_self_apply]
  · intro hI
    apply (hConj hI).congr
    intro q hq
    exact (U.negConj_integrand_eq_conj f g hReflection (uIoc_subset_uIcc hq)).symm

theorem DysonContourArc.integral_negConj_eq_conj {a b : ℝ} (U : DysonContourArc a b)
    (f g : ℂ → ℂ) (hReflection : ∀ q ∈ uIcc a b, g (-conj (U.path q)) = -conj (f (U.path q))) :
    U.negConj.integral g = conj (U.integral f) := by
  unfold DysonContourArc.integral
  calc
    _ = ∫ q in a..b, conj (U.velocity q*f (U.path q)) := by
      apply intervalIntegral.integral_congr
      exact fun q hq => U.negConj_integrand_eq_conj f g hReflection hq
    _ = _ := by simp only [intervalIntegral,integral_conj,map_sub]

theorem DysonContourArc.norm_integral_negConj_eq {a b : ℝ} (U : DysonContourArc a b)
    (f g : ℂ → ℂ) (hReflection : ∀ q ∈ uIcc a b, g (-conj (U.path q)) = -conj (f (U.path q))) :
    ‖U.negConj.integral g‖ = ‖U.integral f‖ := by
  rw [U.integral_negConj_eq_conj f g hReflection,Complex.norm_conj]

end
end AggarwalHuang
