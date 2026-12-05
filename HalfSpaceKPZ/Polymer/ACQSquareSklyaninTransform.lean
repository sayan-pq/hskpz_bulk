module

public import HalfSpaceKPZ.Polymer.ACQSquareLogGammaDensity
public import HalfSpaceKPZ.Polymer.WhittakerSpectralTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The actual square log-gamma Laplace law in spectral coordinates -/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The normalized square spectral expression on the shifted imaginary
line whose two Gamma arguments have real parts one and `2*θ+1`. -/
@[expose] noncomputable def squareLogGammaSklyaninIntegral (n : ℕ) (θ r : ℝ) : ℂ :=
  (∏ _ : Fin (n+1) × Fin (n+1), ((Real.Gamma (2*θ):ℂ))⁻¹) *
    ∫ ξ : Fin (n+1) → ℝ,
      Complex.exp (-(log r:ℂ)*((∑ _ : Fin (n+1), (1:ℂ))+(∑ j, (ξ j:ℂ)*Complex.I)))*
      (∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (1+(ξ p.2:ℂ)*Complex.I))*
      (∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (((2*θ+1:ℝ):ℂ)+(ξ p.2:ℂ)*Complex.I))
    ∂whittakerSklyaninMeasure n

end HalfSpaceKPZ.Polymer
