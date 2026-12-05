module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesAllShapes
public import HalfSpaceKPZ.Polymer.WhittakerProfilePairing

/-! # The same-side Barnes integral for the square log-gamma profile -/

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private theorem whittakerSameSideBarnes_of_integral {n : ℕ} (b : Fin (n+1) → ℝ)
    (h : (∫ ξ : Fin (n+1) → ℝ, ∏ i, whittakerBarnesGammaProduct b b ((ξ i:ℂ)*Complex.I)
          ∂whittakerSklyaninMeasure n) =
      (∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma ((b j:ℂ)+(b i:ℂ))) *
        Complex.exp (whittakerBarnesAbelExponent b b 0:ℂ)) :
    WhittakerSameSideBarnes b := by
  have hExp : (whittakerBarnesAbelExponent b b 0:ℂ) =
      -(log 2:ℂ)*((∑ i, (b i:ℂ))+(∑ i, (b i:ℂ))) := by
    have hTwo : (1:ℝ)+1 = 2 := by norm_num
    simp only [whittakerBarnesAbelExponent,mul_zero,zero_sub,exp_zero,hTwo]
    push_cast
    ring
  unfold WhittakerSameSideBarnes
  rw [h,hExp,Fintype.prod_prod_type,mul_comm]
  congr 1
  exact prod_congr rfl (fun i _ ↦ prod_congr rfl (fun j _ ↦ congrArg Complex.Gamma (add_comm _ _)))

/-- The southeast profile norm has its exact same-side Barnes evaluation
on the distinct-node strip. -/
theorem whittakerSameSideBarnes_of_distinct {n : ℕ} (b : Fin (n+1) → ℝ)
    (hb : ∀ i, 0 < b i) (hInj : Function.Injective b) (hWidth : ∀ i j, b i-b j < 1) :
    WhittakerSameSideBarnes b := by
  apply whittakerSameSideBarnes_of_integral
  simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using
    integral_whittakerBarnes_eq b b hb hb hInj hWidth 0

/-- The southeast profile norm has its exact same-side Barnes evaluation
for arbitrary positive parameters. -/
theorem whittakerSameSideBarnes_of_pos {n : ℕ} (b : Fin (n+1) → ℝ)
    (hb : ∀ i, 0 < b i) : WhittakerSameSideBarnes b := by
  apply whittakerSameSideBarnes_of_integral
  simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using
    integral_whittakerBarnes_eq_of_pos b b hb hb 0

/-- The square-profile pairing at distinct southeast parameters follows
from the computed Barnes integral. -/
theorem grskWhittakerProfilePairing_distinct {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hInj : Function.Injective b)
    (hWidth : ∀ i j, b i-b j < 1) {r : ℝ} (hr : 0 < r) : GRSKWhittakerProfilePairing a b r :=
  grskWhittakerProfilePairing_of_whittakerSameSideBarnes a b ha hb
    (whittakerSameSideBarnes_of_distinct b hb hInj hWidth) hr

end HalfSpaceKPZ.Polymer
