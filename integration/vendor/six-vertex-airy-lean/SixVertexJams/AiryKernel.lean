import SixVertexJams.BrownianGibbs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The extended Airy kernel and its line ensemble law

The Airy function is written as the absolutely convergent vertical-contour
integral with real part of the contour equal to one. The point process law
uses the correlation measures of the actual extended Airy kernel.
-/

namespace SixVertexJams.Airy

open MeasureTheory Set LineEnsemble
open scoped BigOperators ENNReal

noncomputable section

def airyEntire (x : ℝ) (z : ℂ) : ℂ := Complex.exp (((1 / 3 : ℝ) : ℂ) * z ^ 3 - (x : ℂ) * z)

def airyVertical (x c u : ℝ) : ℂ := airyEntire x ((c : ℂ) + (u : ℂ) * Complex.I)

/-- The real Airy function from the line `1 + it` in the contour integral
for `exp(z³ / 3 - x*z)`. -/
def ai (x : ℝ) : ℝ := (∫ t : ℝ, airyVertical x 1 t).re / (2 * Real.pi)

theorem measurable_ai : Measurable ai := by
  let f (z : ℝ × ℝ) := airyVertical z.1 1 z.2
  have h : Continuous f := by unfold f airyVertical airyEntire; fun_prop
  exact (Complex.continuous_re.measurable.comp
    (h.measurable.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).div_const _

def extendedKernel (s x t y : ℝ) : ℝ :=
  if t ≤ s then ∫ u in Ioi (0 : ℝ), Real.exp (u * (t - s)) * ai (x + u) * ai (y + u)
  else -(∫ u in Iio (0 : ℝ), Real.exp (u * (t - s)) * ai (x + u) * ai (y + u))

private def kernelIntegrand (z : (ℝ × ℝ) × (ℝ × ℝ)) (u : ℝ) : ℝ :=
  Real.exp (u * (z.2.1 - z.1.1)) * ai (z.1.2 + u) * ai (z.2.2 + u)

theorem measurable_extendedKernel : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    extendedKernel z.1.1 z.1.2 z.2.1 z.2.2) := by
  have hm : Measurable (Function.uncurry kernelIntegrand) := by
    unfold Function.uncurry kernelIntegrand
    exact ((by fun_prop : Measurable (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      Real.exp (p.2 * (p.1.2.1 - p.1.1.1)))).mul
        (measurable_ai.comp (by fun_prop))).mul (measurable_ai.comp (by fun_prop))
  have hp := (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hn := (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Iio (0 : ℝ)))).measurable.neg
  have hs : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 ≤ z.1.1} :=
    measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
  exact hp.piecewise hs hn

/-- The reference measure for the finite set of observation times. -/
def finiteTimeIntensity (T : Finset ℝ) : Measure (T × ℝ) := Measure.count.prod volume

/-- The prescribed `n`-point density. -/
def correlationDensity (T : Finset ℝ) (n : ℕ) (z : Fin n → T × ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => extendedKernel (z i).1.val (z i).2 (z j).1.val (z j).2)

open Classical in
/-- Sum a test function over ordered tuples of distinct labeled points. -/
def sumDistinctPoints (T : Finset ℝ) (n : ℕ) (L : Ensemble) (f : (Fin n → T × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z : Fin n → T × ℕ, if Function.Injective z then
    f (fun i => ((z i).1, L (z i).2 (z i).1.val)) else 0

/-- The stationary Airy line ensemble, specified by its extended-kernel
determinantal point process on every finite collection of times. -/
def IsStationaryAiryLaw (μ : Measure Ensemble) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ L ∂μ, StrictlyOrdered L) ∧
    ∀ (T : Finset ℝ) (n : ℕ),
      let ν : Measure (Fin n → T × ℝ) := Measure.pi (fun _ : Fin n => finiteTimeIntensity T)
      (∀ᵐ z ∂ν, 0 ≤ correlationDensity T n z) ∧
      ∀ f : (Fin n → T × ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ L, sumDistinctPoints T n L f ∂μ) =
          ∫⁻ z, f z * ENNReal.ofReal (correlationDensity T n z) ∂ν

end

end SixVertexJams.Airy
