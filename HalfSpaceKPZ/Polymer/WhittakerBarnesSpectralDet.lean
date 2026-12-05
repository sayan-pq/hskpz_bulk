module

public import HalfSpaceKPZ.Polymer.ACQSquareMomentDeterminant
public import HalfSpaceKPZ.Polymer.WhittakerBarnesResidueDet
public import HalfSpaceKPZ.Polymer.WhittakerBarnesMoments
public import HalfSpaceKPZ.Polymer.WhittakerSpectralPairing
import Mathlib.Algebra.BigOperators.Intervals

/-! # The Sklyanin integral as the rotated Barnes moment determinant -/

public section

open Finset Matrix MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- Each rotation stays inside the absolute convergence sector. -/
theorem abs_whittakerBarnesRotation_le {n : ℕ} (i : Fin (n+1)) :
    |whittakerBarnesRotation i| ≤ (n:ℝ)*π := by
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have h0 : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
  rw [whittakerBarnesRotation,abs_mul,abs_of_pos pi_pos,mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) pi_pos.le

/-- The moment matrix with its contour measure `dz/(2πi)`. -/
@[expose] noncomputable def whittakerBarnesMomentMatrix {n : ℕ} (a b : Fin (n+1) → ℝ) (t : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  .of fun i j ↦ whittakerBarnesMomentAt a b j.val t (whittakerBarnesRotation i) 0

/-- Andréief in the complex Mellin coordinate. The conversion of the
power determinant contributes one factor of `i` per increasing pair. -/
theorem whittakerBarnes_integrable_and_eq_moment_det {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (t : ℝ) :
    Integrable (fun ξ : Fin (n+1) → ℝ ↦ (∏ i, Complex.exp ((t:ℂ)*(ξ i:ℂ)*Complex.I)*
        whittakerBarnesGammaProduct a b ((ξ i:ℂ)*Complex.I))*
      ((∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
        ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹ : ℝ):ℂ)) ∧
    (∫ ξ : Fin (n+1) → ℝ, (∏ i, Complex.exp ((t:ℂ)*(ξ i:ℂ)*Complex.I)*
        whittakerBarnesGammaProduct a b ((ξ i:ℂ)*Complex.I)) ∂whittakerSklyaninMeasure n) =
      (whittakerBarnesMomentMatrix a b t).det / (2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card := by
  let P (x : ℝ) := Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)*whittakerBarnesGammaProduct a b ((x:ℂ)*Complex.I)
  let V (i j : Fin (n+1)) (x : ℝ) := (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*P x*(x:ℂ)^j.val
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := .of fun i j ↦ ∫ x, V i j x
  have hExp (i : Fin (n+1)) (x : ℝ) :
      Complex.exp (((t:ℂ)+(whittakerBarnesRotation i:ℂ)*Complex.I)*((x:ℂ)*Complex.I)) =
        (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I) := by
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    have he : ((t:ℂ)+(whittakerBarnesRotation i:ℂ)*Complex.I)*((x:ℂ)*Complex.I) =
        (t:ℂ)*(x:ℂ)*Complex.I-(whittakerBarnesRotation i:ℂ)*(x:ℂ) := by
      rw [add_mul]
      linear_combination (whittakerBarnesRotation i:ℂ)*(x:ℂ)*Complex.I_mul_I
    rw [he]
    push_cast [whittakerBarnesRotation]
    ring
  have hInt (i j : Fin (n+1)) (x : ℝ) :
      whittakerBarnesIntegrand a b j.val t (whittakerBarnesRotation i) ((0:ℂ)+(x:ℂ)*Complex.I) =
        Complex.I^j.val*V i j x := by
    rw [zero_add,whittakerBarnesIntegrand,hExp,mul_pow]
    unfold V P
    ring
  have hV (i j : Fin (n+1)) : Integrable (V i j) := by
    have h := integrable_whittakerBarnesIntegrand a b j.val t (whittakerBarnesRotation i) 0
      (by simpa using ha) (by simpa using hb) (abs_whittakerBarnesRotation_le i)
    simp only [Complex.ofReal_zero,hInt] at h
    apply (h.const_mul ((Complex.I^j.val)⁻¹)).congr
    exact ae_of_all _ fun x ↦ by
      dsimp only
      rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero),one_mul]
  have hM : whittakerBarnesMomentMatrix a b t = Matrix.of fun i j ↦
      ((2*(π:ℂ))⁻¹*Complex.I^j.val)*M i j := by
    ext i j
    simp only [whittakerBarnesMomentMatrix,Matrix.of_apply,whittakerBarnesMomentAt,Complex.ofReal_zero,hInt,
      integral_const_mul,M,mul_assoc]
  have hN : ∑ j : Fin (n+1), j.val = (spectrumPairs (n+1)).card := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j),Finset.sum_range_id]
    have hPair := two_mul_card_spectrumPairs (n+1)
    omega
  have hD : (whittakerBarnesMomentMatrix a b t).det =
      (2*(π:ℂ))⁻¹^(n+1)*Complex.I^(spectrumPairs (n+1)).card*M.det := by
    rw [hM,Matrix.det_mul_row,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,hN]
  refine ⟨(sklyanin_prod_integrable_and_eq_moment_det n P hV).1,?_⟩
  change (∫ ξ : Fin (n+1) → ℝ, (∏ i, P (ξ i)) ∂whittakerSklyaninMeasure n) = _
  rw [integral_prod_eq_sklyanin_moment_det n P hV,hD]
  change M.det / _ = _
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_pow,inv_pow,pow_add]
  field_simp [hπ,Complex.I_ne_zero]

/-- The integral identity from the absolutely integrable rotated moments. -/
theorem integral_whittakerBarnes_eq_moment_det {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (t : ℝ) :
    (∫ ξ : Fin (n+1) → ℝ, (∏ i, Complex.exp ((t:ℂ)*(ξ i:ℂ)*Complex.I)*
        whittakerBarnesGammaProduct a b ((ξ i:ℂ)*Complex.I)) ∂whittakerSklyaninMeasure n) =
      (whittakerBarnesMomentMatrix a b t).det / (2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card :=
  (whittakerBarnes_integrable_and_eq_moment_det a b ha hb t).2

/-- The weighted Gamma product is absolutely integrable in Euclidean spectral coordinates. -/
theorem integrable_whittakerBarnesGammaProduct_weighted {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Integrable (fun x : WhittakerSpectrum n ↦
      (∏ i, whittakerBarnesGammaProduct a b ((x i:ℂ)*Complex.I))*(whittakerSpectralWeight x:ℂ)) := by
  let e := MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  have h := he.symm.integrable_comp_of_integrable (whittakerBarnes_integrable_and_eq_moment_det a b ha hb 0).1
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at h
  exact h.congr (ae_of_all _ fun _ ↦ rfl)

end HalfSpaceKPZ.Polymer
