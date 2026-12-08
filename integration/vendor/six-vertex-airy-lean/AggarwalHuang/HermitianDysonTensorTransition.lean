import AggarwalHuang.HermitianBrownianFiniteGrid
import SixVertexJams.BridgeKernelUniqueness
import SixVertexJams.ClosedBridgeMarkov
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Native Dyson transitions from arbitrary Hermitian increments

The actual Gaussian spectral intertwining applies at every Hermitian
matrix, not only at diagonal matrices.  It therefore evaluates every
finite nested tensor expectation by the native Dyson transitions.
The ordered-vector extension is immaterial on actual spectra.
-/

namespace AggarwalHuang

open MeasureTheory
open SixVertexJams SixVertexJams.Dyson
open scoped BoundedContinuousFunction

noncomputable section

def dysonMotionTransitionTest {n : ℕ} {t : ℝ} (ht : 0 < t)
    (g : (Fin n → ℝ) →ᵇ ℝ) : (Fin n → ℝ) →ᵇ ℝ :=
  bridgeTransitionTest (fun y => dysonMotionLaw ht (orderedVector y))
    ((continuous_dysonMotionLaw ht).comp continuous_orderedVector) g

theorem integral_gaussianCoordinate_spectral_transition {n : ℕ} {t : ℝ}
    (ht : 0 < t) (X : HermitianCoordinates n) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ z,g (hermitianCoordinateSpectrum (X+z))
      ∂gaussianCoordinateMeasure (HermitianCoordinate n) t)=
      dysonMotionTransitionTest ht g (hermitianCoordinateSpectrum X) := by
  change _=∫ y,g y ∂dysonMotionMeasure t (orderedVector (hermitianCoordinateSpectrum X))
  have hOrd := orderedVector_eq_of_monotone (hermitianCoordinateSpectrum X)
    (monotone_finiteIncreasingEigenvalues (hermitianOfCoordinates X))
  rw [hOrd,←gaussianCoordinateMeasure_map_add_spectrum ht X]
  exact (integral_map
    (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable.aemeasurable
    g.continuous.aestronglyMeasurable).symm

/-- An arbitrary bounded continuous observation of the past can be
multiplied into the actual Gaussian spectral transition. -/
theorem integral_gaussianCoordinate_spectral_extend_history
    {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsFiniteMeasure μ] {n : ℕ} {t : ℝ} (ht : 0 < t)
    (A : H → HermitianCoordinates n) (hA : Continuous A)
    (f : H →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ p : H × HermitianCoordinates n,f p.1*g (hermitianCoordinateSpectrum (A p.1+p.2))
      ∂μ.prod (gaussianCoordinateMeasure (HermitianCoordinate n) t))=
      ∫ h,f h*dysonMotionTransitionTest ht g (hermitianCoordinateSpectrum (A h)) ∂μ := by
  let F : (H × HermitianCoordinates n) →ᵇ ℝ :=
    (f.compContinuous ⟨Prod.fst,continuous_fst⟩)*
      g.compContinuous ⟨fun p => hermitianCoordinateSpectrum (A p.1+p.2),
        continuous_hermitianCoordinateSpectrum.comp ((hA.comp continuous_fst).add continuous_snd)⟩
  have hInt : Integrable (fun p : H × HermitianCoordinates n =>
      f p.1*g (hermitianCoordinateSpectrum (A p.1+p.2)))
      (μ.prod (gaussianCoordinateMeasure (HermitianCoordinate n) t)) := F.integrable _
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  exact ae_of_all _ fun h => by
    change (∫ z,f h*g (hermitianCoordinateSpectrum (A h+z))
      ∂gaussianCoordinateMeasure (HermitianCoordinate n) t)=_
    rw [integral_const_mul,integral_gaussianCoordinate_spectral_transition ht (A h) g]

abbrev DysonTensorStep (n : ℕ) := {t : ℝ // 0 < t} × ((Fin n → ℝ) →ᵇ ℝ)

def dysonNativeTensorTest {n : ℕ} : List (DysonTensorStep n) → ((Fin n → ℝ) →ᵇ ℝ)
  | [] => 1
  | step::tail => dysonMotionTransitionTest step.1.property (step.2*dysonNativeTensorTest tail)

def hermitianGaussianTensorValue {n : ℕ} (X : HermitianCoordinates n) : List (DysonTensorStep n) → ℝ
  | [] => 1
  | step::tail => ∫ z,step.2 (hermitianCoordinateSpectrum (X+z))*
      hermitianGaussianTensorValue (X+z) tail
      ∂gaussianCoordinateMeasure (HermitianCoordinate n) step.1.val

/-- Every finite nested independent-Gaussian spectral tensor
expectation equals the iterated native Dyson-transition expectation. -/
theorem hermitianGaussianTensorValue_eq_native {n : ℕ}
    (steps : List (DysonTensorStep n)) (X : HermitianCoordinates n) :
    hermitianGaussianTensorValue X steps=dysonNativeTensorTest steps (hermitianCoordinateSpectrum X) := by
  induction steps generalizing X with
  | nil => rfl
  | cons step tail ih =>
    change (∫ z,step.2 (hermitianCoordinateSpectrum (X+z))*hermitianGaussianTensorValue (X+z) tail
      ∂gaussianCoordinateMeasure (HermitianCoordinate n) step.1.val)=_
    simp_rw [ih]
    exact integral_gaussianCoordinate_spectral_transition step.1.property X
      (step.2*dysonNativeTensorTest tail)

end
end AggarwalHuang
