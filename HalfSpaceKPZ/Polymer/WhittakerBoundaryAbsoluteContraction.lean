module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterEigenfunction
public import HalfSpaceKPZ.Polymer.WhittakerBaxterSharedInput

/-! # Absolute-integral identities for the boundary rank contractions -/

noncomputable section

public section

open MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

theorem ofReal_norm_whittakerTerminalLaplace {n : ℕ} (r : ℝ) (x : Fin (n+1) → ℝ) :
    (‖whittakerTerminalLaplace r (whittakerLogCoordinates x)‖:ℂ) =
      whittakerTerminalLaplace r (whittakerLogCoordinates x) := by
  simp only [whittakerTerminalLaplace,Complex.norm_exp,Complex.ofReal_re,Complex.ofReal_exp]

/-- The terminal rank contraction also holds for the total absolute
integrals, with each spectral parameter replaced by its real part. -/
theorem integral_norm_whittakerGiventalLinks_terminalLaplace {n : ℕ} (γ a : ℂ)
    (hs : (γ+a).re < 0) {r : ℝ} (hr : 0 < r) (v w : Fin (n+1) → ℝ) :
    (∫ x : Fin (n+2) → ℝ, ‖whittakerTerminalLaplace r (whittakerLogCoordinates x) *
      whittakerGiventalLink γ (whittakerLogCoordinates x) (whittakerLogCoordinates v) *
        whittakerGiventalLink a (whittakerLogCoordinates x) (whittakerLogCoordinates w)‖) =
      Real.Gamma (-(γ+a).re)*exp ((γ+a).re*log r) *
        ∫ z : Fin (n+1) → ℝ, ‖whittakerTerminalLaplace r (whittakerLogCoordinates z) *
          whittakerBaxterKernel (-a) (whittakerLogCoordinates v) (whittakerLogCoordinates z) *
            whittakerBaxterKernel (-γ) (whittakerLogCoordinates w) (whittakerLogCoordinates z)‖ := by
  have h := integral_whittakerGiventalLinks_terminalLaplace (n := n) (γ.re:ℂ) (a.re:ℂ)
    (by simpa only [Complex.add_re,Complex.ofReal_re] using hs)
    hr (whittakerLogCoordinates v) (whittakerLogCoordinates w) (fun _ ↦ exp_pos _) (fun _ ↦ exp_pos _)
  change (∫ x : Fin (n+2) → ℝ, whittakerTerminalLaplace r (whittakerLogCoordinates x) *
      whittakerGiventalLink (γ.re:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates v) *
        whittakerGiventalLink (a.re:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates w)) =
      Complex.Gamma (-((γ.re:ℂ)+(a.re:ℂ)))*Complex.exp (((γ.re:ℂ)+(a.re:ℂ))*(log r:ℂ)) *
        ∫ z : Fin (n+1) → ℝ, whittakerTerminalLaplace r (whittakerLogCoordinates z) *
          whittakerBaxterKernel (-(a.re:ℂ)) (whittakerLogCoordinates v) (whittakerLogCoordinates z) *
            whittakerBaxterKernel (-(γ.re:ℂ)) (whittakerLogCoordinates w) (whittakerLogCoordinates z) at h
  have hLeft (x : Fin (n+2) → ℝ) :
      (‖whittakerTerminalLaplace r (whittakerLogCoordinates x) *
        whittakerGiventalLink γ (whittakerLogCoordinates x) (whittakerLogCoordinates v) *
          whittakerGiventalLink a (whittakerLogCoordinates x) (whittakerLogCoordinates w)‖:ℂ) =
        whittakerTerminalLaplace r (whittakerLogCoordinates x) *
          whittakerGiventalLink (γ.re:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates v) *
            whittakerGiventalLink (a.re:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates w) := by
    simp only [norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerTerminalLaplace,
      ofReal_norm_whittakerGiventalLink]
  have hRight (z : Fin (n+1) → ℝ) :
      (‖whittakerTerminalLaplace r (whittakerLogCoordinates z) *
        whittakerBaxterKernel (-a) (whittakerLogCoordinates v) (whittakerLogCoordinates z) *
          whittakerBaxterKernel (-γ) (whittakerLogCoordinates w) (whittakerLogCoordinates z)‖:ℂ) =
        whittakerTerminalLaplace r (whittakerLogCoordinates z) *
          whittakerBaxterKernel (-(a.re:ℂ)) (whittakerLogCoordinates v) (whittakerLogCoordinates z) *
            whittakerBaxterKernel (-(γ.re:ℂ)) (whittakerLogCoordinates w) (whittakerLogCoordinates z) := by
    simp only [norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerTerminalLaplace,
      ofReal_norm_whittakerBaxterKernel,Complex.neg_re,Complex.ofReal_neg]
  simp_rw [← hLeft,← hRight,integral_complex_ofReal,← Complex.ofReal_add,← Complex.ofReal_neg,
    Complex.Gamma_ofReal,← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_mul] at h
  simpa only [Complex.add_re] using Complex.ofReal_injective h

end HalfSpaceKPZ.Polymer
