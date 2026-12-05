module

public import HalfSpaceKPZ.Polymer.ACQNodeWhittakerTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The finite inhomogeneous log-gamma square and the row-node determinant -/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The Laplace transform of the southeast gRSK corner from independent
inverse-gamma entries of shapes `ν i - α j`. The corner is the inclusive
one-path square partition function. -/
@[expose] noncomputable def squareSpectralLogGammaLaplace (n : ℕ) (α ν : Fin (n+1) → ℝ) (r : ℝ) : ℝ :=
  ∫ x : (Fin (n+1) × Fin (n+1)) → ℝ, exp (-(r*exp (x (Fin.last n,Fin.last n)))) ∂
    (((Measure.pi (fun p : Fin (n+1) × Fin (n+1) ↦ inverseGammaMeasure (ν p.1-α p.2))).map
      (fun w p ↦ log (w p))).map (grskLogged (geometricRSKRectangle (n+1) (n+1))))

private theorem squareSpectralLogGammaLaplace_eq_diagonal (n : ℕ) (α ν : Fin (n+1) → ℝ)
    (h : ∀ i j, 0 < ν i-α j) {r : ℝ} (hr : 0 < r) :
    (squareSpectralLogGammaLaplace n α ν r:ℂ) =
      (∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma ((ν p.1:ℂ)-(α p.2:ℂ)))⁻¹ *
        ∫ d : GRSKAnchorDiag (n+1), (exp (-1/exp (d 0)-r*exp (d (Fin.last n))):ℂ) *
          grskComplexWhittakerIntegral (fun j ↦ -(α j:ℂ)) d *
          grskComplexWhittakerIntegral (fun j ↦ (ν j:ℂ)) d := by
  let D := Fin (n+1)
  let X := (D × D) → ℝ
  let A (i : D) := (ν i:ℂ)
  let B (j : D) := -(α j:ℂ)
  let C : ℝ := ∏ p : D × D, (Real.Gamma (ν p.1-α p.2))⁻¹
  let W (x : X) := ENNReal.ofReal C * grskSpectralFullOutputWeight ν (fun j ↦ -α j) (expArray x)
  let H (d : GRSKAnchorDiag (n+1)) := (exp (-(r*exp (d (Fin.last n)))):ℂ)
  let test (x : X) := exp (-(r*exp (x (Fin.last n,Fin.last n))))
  have hC : 0 ≤ C := prod_nonneg fun p _ ↦ inv_nonneg.mpr (Real.Gamma_pos_of_pos (h p.1 p.2)).le
  have hAB (i j : D) : 0 < (A i+B j).re := by
    simpa only [A,B,Complex.add_re,Complex.ofReal_re,Complex.neg_re,sub_eq_add_neg] using h i j
  have hW : Measurable W := measurable_const.mul (measurable_grskSpectralFullOutputWeight_expArray _ _)
  have hWfinite (x : X) : W x ≠ ∞ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.ofReal_ne_top
  have hLaw := map_geometricRSK_spectral_logGamma_density ν (fun j ↦ -α j)
    (fun i j ↦ by simpa only [sub_eq_add_neg] using h i j)
  simp only [one_mul,← sub_eq_add_neg] at hLaw
  have hμ : squareSpectralLogGammaLaplace n α ν r = ∫ x, test x ∂volume.withDensity W := by
    unfold squareSpectralLogGammaLaplace
    rw [hLaw]
  have hCast : (∫ x, (test x:ℂ) ∂volume.withDensity W) =
      Complex.ofReal (∫ x, test x ∂volume.withDensity W) :=
    integral_ofReal (𝕜 := ℂ)
  have hPat (γ : D → ℝ) (T : GRSKRectangle (n+1) (n+1)) :
      (grskSpectralPatternLogDensity γ T:ℂ) = grskComplexSpectralPatternExponent (fun i ↦ (γ i:ℂ)) T := by
    simp only [grskSpectralPatternLogDensity,grskComplexSpectralPatternExponent,Complex.ofReal_sub,
      Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul]
  have hDen (x : X) : (W x).toReal • (test x:ℂ) =
      (C:ℂ)*(H (fun i ↦ x (i,i))*grskComplexSpectralFullOutputWeight A B (expArray x)) := by
    have hE : ((grskSpectralFullOutputWeight ν (fun j ↦ -α j) (expArray x)).toReal:ℂ) =
        grskComplexSpectralFullOutputWeight A B (expArray x) := by
      rw [grskSpectralFullOutputWeight,ENNReal.toReal_ofReal (exp_nonneg _),Complex.ofReal_exp]
      unfold grskComplexSpectralFullOutputWeight
      congr 1
      rw [Complex.ofReal_add,Complex.ofReal_add,hPat,hPat]
      simp only [A,B,Complex.ofReal_neg]
      rfl
    rw [Complex.real_smul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,Complex.ofReal_mul,hE]
    unfold test H
    ring
  have hH : Measurable H := by unfold H; fun_prop
  have hHnorm (d : GRSKAnchorDiag (n+1)) : ‖H d‖ ≤ 1 := by
    unfold H
    rw [Complex.norm_of_nonneg (exp_nonneg _),exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hr.le (exp_nonneg _))
  have hN : (C:ℂ) =
      (∏ p : D × D, Complex.Gamma ((ν p.1:ℂ)-(α p.2:ℂ)))⁻¹ := by
    simp only [C,Complex.ofReal_prod,Complex.ofReal_inv,prod_inv_distrib]
    congr 1
    apply prod_congr rfl
    intro p _
    rw [← Complex.ofReal_sub,Complex.Gamma_ofReal]
  rw [hμ,← hCast,integral_withDensity_eq_integral_toReal_smul hW
    (ae_of_all _ fun x ↦ lt_top_iff_ne_top.mpr (hWfinite x))]
  simp_rw [hDen]
  rw [integral_const_mul,integral_grskComplexSpectralFullOutputWeight_mul_diagonal A B hAB H hH hHnorm,hN]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro d
  dsimp only [H,A,B]
  rw [sub_eq_add_neg,exp_add,Complex.ofReal_mul]
  ring

/-- The square contour identity from the required pair of Whittaker profiles. -/
theorem squareSpectralLogGammaLaplace_eq_fixedNodeDet_of_profilePairing (n : ℕ)
    (α ν : Fin (n+1) → ℝ) {r : ℝ} (hr : 0 < r)
    {a b l u : ℝ} (hαinj : Function.Injective α) (hleft : ∀ j, a < α j)
    (hright : ∀ j, α j < b) (hl : 0 < l) (ha : ∀ k, α k-1 < a)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) (hα : ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u)
    (hP : GRSKWhittakerProfilePairing (fun i ↦ ν i-a) (fun i ↦ α i-a) r) :
    (squareSpectralLogGammaLaplace n α ν r:ℂ) = (1+logGammaFixedNodeMatrix α ν r b).det := by
  rw [logGammaFixedNodeMatrix_det_one_add_eq_sklyanin α ν r hαinj hleft hright hl ha hν hα,
    logGammaNodeSklyaninIntegral_eq_diagonal_of_profilePairing n α ν hr hleft
      (fun i ↦ by linarith [(hν i).1,hleft 0,hright 0]) hP]
  exact squareSpectralLogGammaLaplace_eq_diagonal n α ν
    (fun i j ↦ by linarith [(hν i).1,hright j]) hr

end HalfSpaceKPZ.Polymer
