module

public import HalfSpaceKPZ.Polymer.ACQHomogeneousCircleFredholm
public import HalfSpaceKPZ.Polymer.ACQSquareDoubleContour
public import HalfSpaceKPZ.Polymer.FullSpaceAiryLimit

/-! # Reduction of the SHE Laplace formula to a contour comparison -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The initial determinant for the inclusive lattice square, with the
Laplace argument for the centered narrow-wedge height. -/
@[expose] noncomputable def fullOriginSquareCircleDet (t s : ℝ) (N : ℕ) : ℂ :=
  let κ := (t/2)^(1/3:ℝ)
  let n := ⌊t*(N:ℝ)/2⌋.toNat
  let r := exp (t/24-κ*s)*(N:ℝ)^(n+1)
  fredholmPlusDet (volume.restrict (Ioc 0 (2*π)))
    (circleLogGammaKernel (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ 2*latticeTheta N) r (1/2) 0 (1/4))

/-- The remaining contour estimate for the lattice route to the finite-time
crossover law. It compares the entire initial determinant with the
straight-line saddle determinant. -/
@[expose] def FullOriginSquareCircleSaddleLimit : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ s : ℝ,
    let κ := (t/2)^(1/3:ℝ)
    4 ≤ κ →
      Tendsto (fun N : ℕ ↦ fullOriginSquareCircleDet t s N -
        fredholmPlusDet volume (squareVerticalMellinKernel κ N s))
        atTop (𝓝 0)

theorem eventually_fullOriginLaplace_eq_squareCircleDet_of_Barnes
    {t : ℝ} (ht : 0 < t) (s : ℝ) :
    let κ := (t/2)^(1/3:ℝ)
    ∀ᶠ N : ℕ in atTop,
      Complex.ofReal (∫ ω, exp (-(exp (t/24-κ*s)*fullOriginLogGammaApproximation N t ω))
        ∂environmentLaw (latticeTheta N)) = fullOriginSquareCircleDet t s N := by
  intro κ
  filter_upwards [eventually_ge_atTop 1] with N hN
  let n := ⌊t*(N:ℝ)/2⌋.toNat
  let r := exp (t/24-κ*s)*(N:ℝ)^(n+1)
  have hγ : 1 ≤ 2*latticeTheta N := by
    unfold latticeTheta
    linarith [sqrt_nonneg (N:ℝ)]
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hr : 0 < r := by unfold r; positivity
  have hEq := squareLogGammaLaplace_eq_circleFredholm n hγ hr
  have hm : 0 ≤ ⌊t*(N:ℝ)/2⌋ := Int.floor_nonneg.mpr (by positivity)
  simpa only [fullOriginLogGammaApproximation_eq_square N ht.le,← mul_assoc,
    fullOriginSquareCircleDet,n,r,κ,Int.toNat_of_nonneg hm] using hEq

/-- The remaining contour comparison implies the actual full-space SHE
crossover law in its exact time and height normalization. -/
theorem fullSHEAiryCrossoverLaw_of_squareCircleSaddleLimit_of_Barnes
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hcontour : FullOriginSquareCircleSaddleLimit) :
    FullSHEAiryCrossoverLaw F := by
  intro t ht s κ hκ
  have hκ₀ : 0 < κ := by linarith
  have hVertical := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_acqSquareVerticalFredholm hκ₀ s)).congr'
      ((eventually_integrable_acqSquareLeftWeight (show 0 < 2*κ^3 by positivity)).mono fun N hN ↦
        (squareVerticalMellinFredholm_eq_gram hκ₀ N s hN).symm)
  have hCircle := ((hcontour t ht s hκ).add hVertical)
  simp only [κ,sub_add_cancel,zero_add] at hCircle
  have hSquare := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_laplace_fullOriginLogGammaApproximation F ht (exp_nonneg (t/24-κ*s))))
  have hL := tendsto_nhds_unique
    (hSquare.congr' (eventually_fullOriginLaplace_eq_squareCircleDet_of_Barnes ht s)) hCircle
  exact Complex.ofReal_injective hL

end HalfSpaceKPZ.Polymer
