module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesSpectralDet

/-! # A rectangular spectral Barnes integral and its moment minor -/

public section

open Finset Matrix MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- The first rectangular Barnes integral has one more Gamma shape on each
side than it has spectral coordinates. -/
@[expose] noncomputable def whittakerRectangularBarnesIntegral {n : ℕ}
    (a b : Fin (n+2) → ℝ) : ℂ :=
  ∫ ξ : Fin (n+1) → ℝ, (∏ i, whittakerBarnesGammaProduct a b ((ξ i:ℂ)*Complex.I))
    ∂whittakerSklyaninMeasure n

private theorem rectangularBarnes_moment_eq {n : ℕ} (a b : Fin (n+2) → ℝ)
    (i j : Fin (n+1)) (x : ℝ) :
    whittakerBarnesIntegrand a b j.val 0 (whittakerBarnesRotation i) ((0:ℂ)+(x:ℂ)*Complex.I) =
      Complex.I^j.val*((exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*
        whittakerBarnesGammaProduct a b ((x:ℂ)*Complex.I)*(x:ℂ)^j.val) := by
  have hE (x : ℝ) :
      Complex.exp (((whittakerBarnesRotation i):ℂ)*Complex.I*((x:ℂ)*Complex.I)) =
        (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have h : (whittakerBarnesRotation i:ℂ)*Complex.I*((x:ℂ)*Complex.I) =
        -(whittakerBarnesRotation i:ℂ)*(x:ℂ) := by
      linear_combination (whittakerBarnesRotation i:ℂ)*(x:ℂ)*Complex.I_mul_I
    rw [h]
    push_cast [whittakerBarnesRotation]
    ring
  simp only [whittakerBarnesIntegrand,Complex.ofReal_zero,zero_add,mul_pow,hE]
  ring

private theorem integrable_rectangularBarnes_moment {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i j : Fin (n+1)) :
    Integrable (fun x : ℝ ↦ (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*
      whittakerBarnesGammaProduct a b ((x:ℂ)*Complex.I)*(x:ℂ)^j.val) := by
  have hθ : |whittakerBarnesRotation i| ≤ (n+1:ℕ)*π :=
    (abs_whittakerBarnesRotation_le i).trans (by push_cast; linarith [pi_pos])
  have hI := integrable_whittakerBarnesIntegrand a b j.val 0 (whittakerBarnesRotation i) 0
    (by simpa only [add_zero] using ha) (by simpa only [sub_zero] using hb) hθ
  refine (hI.const_mul (Complex.I^j.val)⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Complex.ofReal_zero]
  rw [rectangularBarnes_moment_eq,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero),one_mul]

/-- Andréief identifies the rectangular integral with the minor containing
all rotations that stay inside the absolute-convergence strip. -/
theorem whittakerRectangularBarnesIntegral_eq_moment_minor {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    whittakerRectangularBarnesIntegral a b =
      (Matrix.of fun i j : Fin (n+1) ↦
        whittakerBarnesMomentAt a b j.val 0 (whittakerBarnesRotation i.succ+π) 0).det /
      (2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card := by
  let W (x : ℝ) := whittakerBarnesGammaProduct a b ((x:ℂ)*Complex.I)
  let V (i j : Fin (n+1)) (x : ℝ) := (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*W x*(x:ℂ)^j.val
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := .of fun i j ↦ ∫ x, V i j x
  have hRotate (i : Fin (n+1)) : whittakerBarnesRotation i.succ+π = whittakerBarnesRotation i := by
    simp only [whittakerBarnesRotation,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    ring
  have hMoment (i j : Fin (n+1)) (x : ℝ) :
      whittakerBarnesIntegrand a b j.val 0 (whittakerBarnesRotation i) ((0:ℂ)+(x:ℂ)*Complex.I) =
        Complex.I^j.val*V i j x := rectangularBarnes_moment_eq a b i j x
  have hM : (Matrix.of fun i j : Fin (n+1) ↦
        whittakerBarnesMomentAt a b j.val 0 (whittakerBarnesRotation i.succ+π) 0) =
      Matrix.of fun i j ↦ ((2*(π:ℂ))⁻¹*Complex.I^j.val)*M i j := by
    ext i j
    simp only [Matrix.of_apply,hRotate,whittakerBarnesMomentAt,Complex.ofReal_zero,hMoment,
      integral_const_mul,M,mul_assoc]
  have hN : ∑ j : Fin (n+1), j.val = (spectrumPairs (n+1)).card := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j),Finset.sum_range_id]
    have hPair := two_mul_card_spectrumPairs (n+1)
    omega
  have hD : (Matrix.of fun i j : Fin (n+1) ↦
      whittakerBarnesMomentAt a b j.val 0 (whittakerBarnesRotation i.succ+π) 0).det =
      (2*(π:ℂ))⁻¹^(n+1)*Complex.I^(spectrumPairs (n+1)).card*M.det := by
    rw [hM,Matrix.det_mul_row,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,hN]
  change (∫ ξ : Fin (n+1) → ℝ, (∏ i, W (ξ i)) ∂whittakerSklyaninMeasure n) = _
  rw [integral_prod_eq_sklyanin_moment_det n W (integrable_rectangularBarnes_moment a b ha hb),hD]
  change M.det / _ = _
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_pow,inv_pow,pow_add]
  field_simp [hπ,Complex.I_ne_zero]

end HalfSpaceKPZ.Polymer
