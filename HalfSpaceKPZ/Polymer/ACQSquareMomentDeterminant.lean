module

public import HalfSpaceKPZ.Polymer.ACQSquareSklyaninTransform
public import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds
public import HalfSpaceKPZ.Polymer.WhittakerSklyaninVandermonde
import HalfSpaceKPZ.Polymer.FredholmFiniteAndreief

/-! # A finite moment determinant for the square log-gamma spectral integral -/

public section

open Finset Real MeasureTheory Matrix
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Each matrix entry is a scalar Mellin integral, with the power and
exponential factors coming from the two Vandermonde determinants. -/
@[expose] noncomputable def squareSklyaninMomentMatrix (n : ℕ) (θ r : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  .of fun i j ↦ ∫ x : ℝ, (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*
    squareSklyaninMomentWeight n θ r x*(x:ℂ)^j.val

private theorem det_spectral_power_matrix {d : ℕ} (ξ : Fin d → ℝ) :
    (Matrix.of fun i j : Fin d ↦ (ξ j:ℂ)^i.val).det = ((Matrix.vandermonde ξ).det:ℂ) := by
  rw [← Complex.ofRealHom_eq_coe,Complex.ofRealHom.map_det]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.vandermonde]

private theorem det_spectral_exponential_matrix {n : ℕ} (W : ℝ → ℂ) (ξ : Fin (n+1) → ℝ) :
    (Matrix.of fun i j : Fin (n+1) ↦ (exp (π*(2*(i.val:ℝ)-(n:ℝ))*ξ j):ℂ)*W (ξ j)).det =
      (∏ j, W (ξ j))*((Matrix.vandermonde (fun j ↦ exp (2*π*ξ j))).det:ℂ)*
        (exp (-π*(n:ℝ)*∑ j, ξ j):ℂ) := by
  let w (j : Fin (n+1)) := W (ξ j)*(exp (-π*(n:ℝ)*ξ j):ℂ)
  have hExp (i j : Fin (n+1)) :
      (exp (π*(2*(i.val:ℝ)-(n:ℝ))*ξ j):ℂ)*W (ξ j) =
        w j*((exp (2*π*ξ j):ℂ)^i.val) := by
    rw [← Complex.ofReal_pow,← exp_natCast_mul]
    unfold w
    conv_rhs => rw [mul_assoc,← Complex.ofReal_mul,← exp_add]
    have h : -π*(n:ℝ)*ξ j + (i.val:ℝ)*(2*π*ξ j) = π*(2*(i.val:ℝ)-(n:ℝ))*ξ j := by ring
    rw [h,mul_comm]
  simp_rw [hExp]
  have hdet := Matrix.det_mul_row w (Matrix.of fun i j ↦ (exp (2*π*ξ j):ℂ)^i.val)
  simp only [Matrix.of_apply] at hdet
  rw [hdet]
  rw [det_spectral_power_matrix]
  unfold w
  rw [prod_mul_distrib,← Complex.ofReal_prod,← exp_sum,← mul_sum]
  ring

/-- A product weight integrated against Sklyanin measure is a determinant
of scalar Mellin moments. -/
theorem sklyanin_prod_integrable_and_eq_moment_det (n : ℕ) (W : ℝ → ℂ)
    (hW : ∀ i j : Fin (n+1), Integrable (fun x : ℝ ↦
      (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*W x*(x:ℂ)^j.val)) :
    Integrable (fun ξ : Fin (n+1) → ℝ ↦ (∏ j, W (ξ j))*
      ((∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
        ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹ : ℝ):ℂ)) ∧
    (∫ ξ : Fin (n+1) → ℝ, (∏ j, W (ξ j)) ∂whittakerSklyaninMeasure n) =
      (Matrix.of fun i j : Fin (n+1) ↦ ∫ x : ℝ,
        (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*W x*(x:ℂ)^j.val).det /
        ((2*π:ℝ):ℂ)^(n+1+(spectrumPairs (n+1)).card) := by
  let D := Fin (n+1)
  let A (ξ : D → ℝ) :=
    (∏ p : D × D, if p.1 = p.2 then 1 else
      ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹)
  let B := (2*π)^(n+1)*(((n+1).factorial:ℕ):ℝ)
  let C := B*(2*π)^(spectrumPairs (n+1)).card
  let P (ξ : D → ℝ) := ∏ j, W (ξ j)
  let f (i : D) (x : ℝ) := (x:ℂ)^i.val
  let g (i : D) (x : ℝ) :=
    (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*W x
  let M : Matrix D D ℂ := .of fun i j ↦ ∫ x, g i x*f j x
  have hA (ξ : D → ℝ) : 0 ≤ A ξ := by
    apply prod_nonneg
    intro p _
    split <;> positivity
  have hB : 0 < B := by unfold B; positivity
  have hAW (ξ : D → ℝ) : A ξ =
      (Matrix.vandermonde ξ).det * (Matrix.vandermonde (fun i ↦ exp (2*π*ξ i))).det *
        exp (-π*(n:ℝ)*∑ i, ξ i)/(2*π)^(spectrumPairs (n+1)).card :=
    whittakerSklyanin_weight_vandermonde ξ
  have mA : Measurable (fun ξ : D → ℝ ↦ ENNReal.ofReal (A ξ/B)) := by
    simp_rw [hAW,Matrix.det_vandermonde]
    fun_prop
  have hPoint (ξ : D → ℝ) :
      (A ξ/B:ℝ) • P ξ =
        (C:ℂ)⁻¹*((Matrix.of fun i j ↦ f i (ξ j)).det*(Matrix.of fun i j ↦ g i (ξ j)).det) := by
    unfold f g P
    rw [hAW,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,
      det_spectral_power_matrix,det_spectral_exponential_matrix]
    have hC' : (C:ℂ) = (B:ℂ)*(((2*π)^(spectrumPairs (n+1)).card:ℝ):ℂ) := by
      unfold C
      rw [Complex.ofReal_mul]
    rw [hC',mul_inv]
    ring
  have hfg (i j : D) : Integrable (fun x ↦ f i x*g j x) :=
    (hW j i).congr (ae_of_all _ fun x ↦ by unfold f g; ring)
  constructor
  · have hi := (integrable_det_mul_det_pi volume f g hfg).const_mul (C:ℂ)⁻¹
    rw [← volume_pi] at hi
    have hj : Integrable (fun ξ ↦ (A ξ/B:ℝ) • P ξ) := hi.congr (ae_of_all _ fun ξ ↦ (hPoint ξ).symm)
    refine (hj.const_mul (B:ℂ)).congr (ae_of_all _ fun ξ ↦ ?_)
    change (B:ℂ)*((A ξ/B:ℝ) • P ξ) = P ξ*(A ξ:ℂ)
    rw [Complex.real_smul,Complex.ofReal_div]
    have hB' : (B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
    field_simp
  have hInt :
      (∫ ξ : D → ℝ, P ξ ∂whittakerSklyaninMeasure n) =
        (C:ℂ)⁻¹*((((n+1).factorial):ℕ):ℂ)*M.det := by
    change (∫ ξ, P ξ ∂volume.withDensity fun ξ ↦ ENNReal.ofReal (A ξ/B)) = _
    rw [integral_withDensity_eq_integral_toReal_smul mA (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (hA _) hB.le),hPoint]
    rw [integral_const_mul,volume_pi,integral_det_mul_det_pi volume f g]
    · simp only [D,Fintype.card_fin,M,f,g]
      ring
    · exact hfg
  change (∫ ξ, P ξ ∂whittakerSklyaninMeasure n) = M.det / _
  rw [hInt]
  have hConst : (C:ℂ) =
      ((2*π:ℝ):ℂ)^(n+1+(spectrumPairs (n+1)).card)*((((n+1).factorial):ℕ):ℂ) := by
    simp only [C,B,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,pow_add]
    ring
  rw [hConst]
  have hF : (((n+1).factorial:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  simp only [mul_inv,div_eq_mul_inv]
  calc
    _ = (M.det / ((2*π:ℝ):ℂ)^(n+1+(spectrumPairs (n+1)).card)) *
        ((((n+1).factorial:ℕ):ℂ)⁻¹*(((n+1).factorial:ℕ):ℂ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hF,mul_one]; rfl

/-- A product weight integrated against Sklyanin measure is a determinant
of scalar Mellin moments. -/
theorem integral_prod_eq_sklyanin_moment_det (n : ℕ) (W : ℝ → ℂ)
    (hW : ∀ i j : Fin (n+1), Integrable (fun x : ℝ ↦
      (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*W x*(x:ℂ)^j.val)) :
    (∫ ξ : Fin (n+1) → ℝ, (∏ j, W (ξ j)) ∂whittakerSklyaninMeasure n) =
      (Matrix.of fun i j : Fin (n+1) ↦ ∫ x : ℝ,
        (exp (π*(2*(i.val:ℝ)-(n:ℝ))*x):ℂ)*W x*(x:ℂ)^j.val).det /
        ((2*π:ℝ):ℂ)^(n+1+(spectrumPairs (n+1)).card) :=
  (sklyanin_prod_integrable_and_eq_moment_det n W hW).2

end HalfSpaceKPZ.Polymer
