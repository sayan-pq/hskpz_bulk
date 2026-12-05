module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesCompanionLimit
public import HalfSpaceKPZ.Polymer.WhittakerRectangularBarnesComplexShapes
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Sklyanin normalization and the one-coordinate mixed Barnes formula -/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The two opposite skew Gamma factors, expressed on a common contour. -/
theorem whittakerSklyanin_ordered_gamma_product_eq_verticalPairs {d : ℕ} (δ : ℝ) (y : Fin d → ℝ) :
    let z := finiteVerticalPoint (fun _ : Fin d ↦ δ) y
    (((∏ p : Fin d × Fin d, if p.1 = p.2 then 1 else
      ‖Complex.Gamma (((y p.1-y p.2:ℝ):ℂ)*Complex.I)‖⁻¹):ℝ):ℂ) =
        ∏ p ∈ spectrumPairs d, ((z p.1-z p.2)*Complex.sin ((π:ℂ)*(z p.1-z p.2))/(-(π:ℂ))) := by
  intro z
  rw [whittakerSklyanin_ordered_gamma_product,Complex.ofReal_prod]
  apply prod_congr rfl
  intro p _
  have hZ : z p.1-z p.2 = (↑(y p.1-y p.2):ℂ)*Complex.I := by
    unfold z finiteVerticalPoint
    push_cast
    ring
  rw [hZ,← mul_assoc (π:ℂ),Complex.sin_mul_I]
  have hE : (↑(y p.1-y p.2):ℂ) = -(↑(y p.2-y p.1):ℂ) := by
    push_cast
    ring
  rw [hE,mul_neg,Complex.sinh_neg]
  push_cast
  ring_nf
  simp only [Complex.I_sq,mul_neg,neg_neg,mul_one,sub_eq_add_neg]

/-- Rewriting a Sklyanin integral as an ordinary real product integral
with the complex contour pair factors. -/
theorem integral_whittakerSklyaninMeasure_eq_verticalPairs {n : ℕ}
    (δ : ℝ) (T : (Fin (n+1) → ℝ) → ℂ) :
    let z (y : Fin (n+1) → ℝ) := finiteVerticalPoint (fun _ ↦ δ) y
    (∫ y, T y ∂whittakerSklyaninMeasure n) =
      (∫ y, T y*(∏ p ∈ spectrumPairs (n+1),
        (z y p.1-z y p.2)*Complex.sin ((π:ℂ)*(z y p.1-z y p.2))/(-(π:ℂ)))) /
        (((2*(π:ℂ))^(n+1))*(((n+1).factorial:ℕ):ℂ)) := by
  intro z
  let A (y : Fin (n+1) → ℝ) := (∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
    ‖Complex.Gamma (((y p.1-y p.2:ℝ):ℂ)*Complex.I)‖⁻¹)
  let B := (2*π)^(n+1)*(((n+1).factorial:ℕ):ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hA (y : Fin (n+1) → ℝ) : 0 ≤ A y := by
    unfold A
    exact prod_nonneg fun _ _ ↦ ite_nonneg zero_le_one (inv_nonneg.mpr (norm_nonneg _))
  have mA : Measurable A := by
    simp_rw [A,whittakerSklyanin_ordered_gamma_product]
    apply Finset.measurable_fun_prod
    intro p _
    exact (show Continuous (fun x : Fin (n+1) → ℝ ↦
      (x p.2-x p.1)*sinh (π*(x p.2-x p.1))/π) by fun_prop).measurable
  change (∫ x, T x ∂volume.withDensity (fun y ↦ ENNReal.ofReal (A y/B))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (mA.div_const B).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (hA y) hB.le),Complex.real_smul,Complex.ofReal_div,
    whittakerSklyanin_ordered_gamma_product_eq_verticalPairs δ y]
  simp only [B,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  ring

/-- Reflection of the imaginary spectrum preserves the Sklyanin integral. -/
theorem integral_whittakerSklyaninMeasure_neg {n : ℕ} (T : (Fin (n+1) → ℝ) → ℂ) :
    (∫ y, T (-y) ∂whittakerSklyaninMeasure n) = ∫ y, T y ∂whittakerSklyaninMeasure n := by
  let z := finiteVerticalPoint (fun _ : Fin (n+1) ↦ (0:ℝ))
  let D (y : Fin (n+1) → ℝ) : ℂ := ∏ q ∈ spectrumPairs (n+1),
    (z y q.1-z y q.2)*Complex.sin ((π:ℂ)*(z y q.1-z y q.2))/(-(π:ℂ))
  have hD (y : Fin (n+1) → ℝ) : D (-y) = D y := by
    unfold D
    apply prod_congr rfl
    intro q _
    have h (i : Fin (n+1)) : z (-y) i = -(z y i) := by
      simp [z,finiteVerticalPoint]
    simp only [h]
    rw [show -(z y q.1)- -(z y q.2) = -(z y q.1-z y q.2) by ring,
      mul_neg,Complex.sin_neg,neg_mul_neg]
  rw [integral_whittakerSklyaninMeasure_eq_verticalPairs 0 (fun y ↦ T (-y)),
    integral_whittakerSklyaninMeasure_eq_verticalPairs 0 T]
  congr 1
  change (∫ y, T (-y)*D y) = ∫ y, T y*D y
  let e := MeasurableEquiv.neg (Fin (n+1) → ℝ)
  have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  rw [← he.integral_comp' (fun y ↦ T y*D y)]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  change T (-y)*D y = T (-y)*D (-y)
  rw [hD]

/-- The mixed Barnes integral written with the ordinary Sklyanin measure. -/
theorem mixedBarnesIntegral_eq_sklyanin {n : ℕ} (a : Fin (n+2) → ℂ) (β : Fin (n+1) → ℂ) (δ : ℝ) :
    let z (y : Fin (n+1) → ℝ) := finiteVerticalPoint (fun _ ↦ δ) y
    mixedBarnesIntegral a β δ =
      ∫ y, (∏ j, mixedBarnesCoordinateFactor a β (z y j))*
        (∏ q ∈ spectrumPairs (n+1), (Complex.Gamma (z y q.1+z y q.2))⁻¹)
        ∂whittakerSklyaninMeasure n := by
  intro z
  rw [integral_whittakerSklyaninMeasure_eq_verticalPairs δ]
  unfold mixedBarnesIntegral mixedBarnesProduct
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  simp only [mixedBarnesPairFactor,prod_mul_distrib]
  ring

/-- The mixed Barnes evaluation with one spectral coordinate is the
rectangular Barnes formula with two shapes on each side. -/
theorem mixedBarnesIntegral_width_one_eq_gamma (a : Fin 2 → ℂ) (β : Fin 1 → ℂ)
    {δ : ℝ} (ha : ∀ i, δ < (a i).re) (hβ : |(β 0).re| < δ) :
    mixedBarnesIntegral (n := 0) a β δ = mixedBarnesGammaValue a β := by
  let P (i : Fin 2) : ℂ := if i = 0 then (δ:ℂ)+β 0 else (δ:ℂ)-β 0
  let Q (i : Fin 2) : ℂ := a i-(δ:ℂ)
  have hP (i : Fin 2) : 0 < (P i).re := by
    by_cases hi : i=0
    · simp only [P,hi,ite_true,Complex.add_re,Complex.ofReal_re]
      linarith [(abs_lt.mp hβ).1]
    · simp only [P,ite_eq_right hi,Complex.sub_re,Complex.ofReal_re]
      linarith [(abs_lt.mp hβ).2]
  have hQ (i : Fin 2) : 0 < (Q i).re := by
    simpa only [Q,Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr (ha i)
  have hOne : spectrumPairs 1 = ∅ := by decide
  have hTwo : spectrumPairs 2 = {(0,1)} := by decide
  have h := whittakerRectangularBarnesComplexIntegral_eq_gamma (n := 0) P Q hP hQ
  have hL : whittakerRectangularBarnesComplexIntegral (n := 0) P Q = mixedBarnesIntegral (n := 0) a β δ := by
    rw [whittakerRectangularBarnesComplexIntegral,integral_whittakerSklyaninMeasure_eq_verticalPairs δ]
    simp only [mixedBarnesIntegral,mixedBarnesProduct,hOne,prod_empty,mul_one,mixedBarnesCoordinateFactor,
      finiteVerticalPoint]
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun y ↦ ?_
    apply prod_congr rfl
    intro i _
    let w := (δ:ℂ)+(y i:ℂ)*Complex.I
    have hNeg : (∏ j, Complex.Gamma (Q j-(y i:ℂ)*Complex.I)) =
        ∏ j, Complex.Gamma (a j-w) := by
      apply prod_congr rfl
      intro j _
      congr 1
      unfold Q w
      ring
    have hPos : (∏ j, Complex.Gamma (P j+(y i:ℂ)*Complex.I)) =
        (∏ j, Complex.Gamma (β j+w))*(∏ j, Complex.Gamma (-β j+w)) := by
      rw [Fin.prod_univ_two (fun j ↦ Complex.Gamma (P j+(y i:ℂ)*Complex.I)),
        Fin.prod_univ_one (fun j ↦ Complex.Gamma (β j+w)),
        Fin.prod_univ_one (fun j ↦ Complex.Gamma (-β j+w))]
      simp only [P,ite_true,ite_eq_right (show (1:Fin 2) ≠ 0 by decide),w]
      congr 1 <;> ring_nf
    rw [hNeg,hPos]
    ring
  have hR : (∏ i, ∏ j, Complex.Gamma (P i+Q j))/Complex.Gamma ((∑ i, P i)+(∑ j, Q j)) =
      mixedBarnesGammaValue a β := by
    unfold mixedBarnesGammaValue
    rw [prod_comm]
    simp only [P,Q,Fin.prod_univ_one,Fin.prod_univ_two,Fin.sum_univ_two,ite_true,show (1:Fin 2) ≠ 0 by decide,
      ite_false,hTwo,prod_singleton]
    congr 1 <;> ring_nf
  exact hL.symm.trans (h.trans hR)

end HalfSpaceKPZ.Polymer
