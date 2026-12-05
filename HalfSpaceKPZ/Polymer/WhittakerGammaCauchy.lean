module

public import HalfSpaceKPZ.Polymer.CauchyPairProduct
public import HalfSpaceKPZ.Polymer.WhittakerGammaRegulator
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Cauchy determinant factorization of the Whittaker Gram regulator -/

public section

open Equiv Finset Matrix Real

namespace HalfSpaceKPZ.Polymer

/-- The shifted spectral differences in the regulated Bump–Stade product. -/
@[expose] def whittakerGramDifference (ε x y : ℝ) : ℂ :=
  (ε:ℂ)+((y-x:ℝ):ℂ)*Complex.I

/-- Multiplying the regulated Gamma product by the two linear
Vandermondes extracts a determinant of simple Cauchy poles. All the
remaining Gamma arguments have real part `1+ε`. -/
theorem whittakerGammaGram_mul_vandermonde {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x y : Fin (n+1) → ℝ) :
    ((Matrix.vandermonde x).det:ℂ)*((Matrix.vandermonde y).det:ℂ)*
        (∏ i, ∏ j, Complex.Gamma (whittakerGramDifference ε (x j) (y i))) =
      (Matrix.of fun i j ↦ (whittakerGramDifference ε (x j) (y i))⁻¹).det *
        ∏ i, ∏ j, Complex.Gamma (whittakerGramDifference ε (x j) (y i)+1) := by
  let X (i : Fin (n+1)) := (ε:ℂ)+(y i:ℂ)*Complex.I
  let Y (j : Fin (n+1)) := (x j:ℂ)*Complex.I
  let Z i j := whittakerGramDifference ε (x j) (y i)
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of fun i j ↦ (Z i j)⁻¹
  have hZ (i j : Fin (n+1)) : X i-Y j = Z i j := by unfold X Y Z whittakerGramDifference; push_cast; ring
  have hZ₀ (i j : Fin (n+1)) : Z i j ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Z,whittakerGramDifference,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero,Complex.zero_re] at hr
    exact hε.ne' hr
  by_cases hx : Function.Injective x
  · have hY : Function.Injective Y := by
      intro i j he
      apply hx
      simpa [Y,Complex.mul_im] using congrArg Complex.im he
    have hd := det_cauchy_eq_pairProduct X Y hY (fun i j ↦ sub_ne_zero.mp (hZ i j ▸ hZ₀ i j))
    simp_rw [hZ] at hd
    have hP : ((∏ p ∈ spectrumPairs (n+1), (X p.2-X p.1)) *
        (∏ p ∈ spectrumPairs (n+1), (Y p.1-Y p.2))) =
        ((Matrix.vandermonde x).det:ℂ)*((Matrix.vandermonde y).det:ℂ) := by
      rw [Matrix.det_vandermonde,Matrix.det_vandermonde,
        ← prod_spectrumPairs_eq_iterated (fun p ↦ x p.2-x p.1),
        ← prod_spectrumPairs_eq_iterated (fun p ↦ y p.2-y p.1)]
      push_cast
      rw [← prod_mul_distrib,← prod_mul_distrib]
      apply prod_congr rfl
      intro p _
      have he : (X p.2-X p.1)*(Y p.1-Y p.2) =
          ((x p.2:ℂ)-(x p.1:ℂ))*((y p.2:ℂ)-(y p.1:ℂ)) := by
        unfold X Y
        calc
          _ = -Complex.I^2*(((x p.2:ℂ)-(x p.1:ℂ))*((y p.2:ℂ)-(y p.1:ℂ))) := by ring
          _ = _ := by rw [Complex.I_sq,neg_neg,one_mul]
      exact he
    rw [hP] at hd
    have hD : (∏ i, ∏ j, Z i j) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ ↦ hZ₀ i j
    have hdet := (eq_div_iff hD).mp hd
    change _ = M.det*∏ i, ∏ j, Complex.Gamma (Z i j+1)
    simp_rw [Complex.Gamma_add_one _ (hZ₀ _ _),prod_mul_distrib]
    rw [← mul_assoc,hdet]
  · have hX : (Matrix.vandermonde x).det = 0 := by
      by_contra h
      exact hx (Matrix.det_vandermonde_ne_zero_iff.mp h)
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i,j,hij,hne⟩ := hx
    have hM : M.det = 0 := Matrix.det_zero_of_column_eq hne fun k ↦ by
      simp only [M,Matrix.of_apply,Z,hij]
    change _ = M.det*_
    simp [hX,hM]

/-- Each term in the regulated Gram product contains only one matched
Gamma pole per spectral coordinate. Every unmatched factor is evaluated
in the regular right half-plane. -/
theorem whittakerGammaGram_eq_sum_matched {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x y : Fin (n+1) → ℝ) :
    let Z := fun i j ↦ whittakerGramDifference ε (x j) (y i)
    let z := (((n+1:ℕ):ℂ)*(ε:ℂ)) + (∑ i : Fin (n+1), ((y i:ℂ)-(x i:ℂ)))*Complex.I
    Complex.exp (-z*(log ε:ℂ)) * (((Matrix.vandermonde x).det:ℂ)*((Matrix.vandermonde y).det:ℂ)*
        (∏ i, ∏ j, Complex.Gamma (Z i j))) =
      ∑ σ : Perm (Fin (n+1)), ((Equiv.Perm.sign σ:ℤ):ℂ)*
        (∏ j, whittakerGammaRegulator ε ((y (σ j)-x j)/(2*π))) *
        ∏ j, ∏ i ∈ univ.erase (σ j), Complex.Gamma (Z i j+1) := by
  intro Z z
  let E := Complex.exp (-z*(log ε:ℂ))
  let g i j := Complex.Gamma (Z i j+1)
  have hZ₀ (i j : Fin (n+1)) : Z i j ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Z,whittakerGramDifference,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero,Complex.zero_re] at hr
    exact hε.ne' hr
  have hG (σ : Perm (Fin (n+1))) : (∑ j, Z (σ j) j) = z := by
    simp only [Z,z,whittakerGramDifference,Complex.ofReal_sub,sum_add_distrib,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,sum_sub_distrib]
    rw [Equiv.sum_comp σ (fun j ↦ (y j:ℂ))]
  have hE (σ : Perm (Fin (n+1))) : E = ∏ j, Complex.exp (-(Z (σ j) j)*(log ε:ℂ)) := by
    unfold E
    rw [← Complex.exp_sum,← sum_mul,sum_neg_distrib,hG]
  have hR (i j : Fin (n+1)) : whittakerGammaRegulator ε ((y i-x j)/(2*π)) =
      Complex.exp (-(Z i j)*(log ε:ℂ))*Complex.Gamma (Z i j) := by
    unfold whittakerGammaRegulator Z whittakerGramDifference
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero pi_ne_zero)]
  change E * _ = _
  rw [whittakerGammaGram_mul_vandermonde hε x y,Matrix.det_apply']
  simp only [Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  have hP : (∏ i, ∏ j, g i j) = (∏ j, g (σ j) j)*
      ∏ j, ∏ i ∈ univ.erase (σ j), g i j := by
    rw [prod_comm,← prod_mul_distrib]
    exact prod_congr rfl fun j _ ↦ (mul_prod_erase _ _ (mem_univ (σ j))).symm
  change E*((((Equiv.Perm.sign σ:ℤ):ℂ)*∏ j, (Z (σ j) j)⁻¹)*(∏ i, ∏ j, g i j)) = _
  rw [← mul_assoc,hP,hE σ]
  simp_rw [hR]
  rw [prod_mul_distrib]
  have hM : (∏ j, (Z (σ j) j)⁻¹)*(∏ j, g (σ j) j) = ∏ j, Complex.Gamma (Z (σ j) j) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    unfold g
    rw [Complex.Gamma_add_one _ (hZ₀ _ _),← mul_assoc,inv_mul_cancel₀ (hZ₀ _ _),one_mul]
  rw [show (∏ j, Complex.exp (-(Z (σ j) j)*(log ε:ℂ)))*
      (((Equiv.Perm.sign σ:ℤ):ℂ)*∏ j, (Z (σ j) j)⁻¹)*
      ((∏ j, g (σ j) j)*(∏ j, ∏ i ∈ univ.erase (σ j), g i j)) =
      ((Equiv.Perm.sign σ:ℤ):ℂ)*((∏ j, Complex.exp (-(Z (σ j) j)*(log ε:ℂ)))*
        ((∏ j, (Z (σ j) j)⁻¹)*(∏ j, g (σ j) j)))*
      (∏ j, ∏ i ∈ univ.erase (σ j), g i j) by ring,hM]

private theorem sinh_mul_shiftedGamma_pair (x : ℝ) :
    ((sinh (π*x)/π:ℝ):ℂ)*Complex.Gamma ((x:ℂ)*Complex.I+1)*
      Complex.Gamma (-(x:ℂ)*Complex.I+1) = (x:ℂ) := by
  by_cases hx : x = 0
  · simp [hx]
  let z := (x:ℂ)*Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
  have hs : sinh (π*x) ≠ 0 := sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero hx)
  have hS : Complex.sin ((π:ℂ)*z) = (sinh (π*x):ℂ)*Complex.I := by
    unfold z
    rw [← mul_assoc,← Complex.ofReal_mul,Complex.sin_mul_I,← Complex.ofReal_sinh]
  have hG := Complex.Gamma_mul_Gamma_one_sub z
  rw [show 1-z = -z+1 by ring,hS] at hG
  rw [Complex.ofReal_div,neg_mul]
  change (sinh (π*x):ℂ)/(π:ℂ)*Complex.Gamma (z+1)*Complex.Gamma (-z+1) = _
  rw [Complex.Gamma_add_one _ hz,mul_left_comm _ z, mul_assoc z, mul_assoc _ (Complex.Gamma z),hG]
  unfold z
  field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr hs,Complex.ofReal_ne_zero.mpr pi_ne_zero]

/-- The residual shifted Gamma product on the matched diagonal cancels
the hyperbolic factors in one Sklyanin density, including coincident
spectral coordinates. -/
theorem whittakerGammaGram_diagonal_hyperbolic_cancel {n : ℕ} (x : Fin (n+1) → ℝ) :
    (∏ p ∈ spectrumPairs (n+1), ((sinh (π*(x p.2-x p.1))/π:ℝ):ℂ)) *
      (∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
        Complex.Gamma (whittakerGramDifference 0 (x p.2) (x p.1)+1)) =
      ((Matrix.vandermonde x).det:ℂ) := by
  rw [prod_all_pairs_eq_prod_spectrumPairs _ (by intro i; simp),← prod_mul_distrib,
    Matrix.det_vandermonde,← prod_spectrumPairs_eq_iterated (fun p ↦ x p.2-x p.1)]
  simp only [Complex.ofReal_prod]
  apply prod_congr rfl
  intro p hp
  have h : p.1 < p.2 := by simpa [spectrumPairs] using hp
  simp only [whittakerGramDifference,Complex.ofReal_zero,zero_add,Prod.swap,
    ite_eq_right h.ne,ite_eq_right h.ne.symm]
  have hneg : ((x p.1-x p.2:ℝ):ℂ) = -((x p.2-x p.1:ℝ):ℂ) := by push_cast; ring
  rw [hneg]
  calc
    _ = ((sinh (π*(x p.2-x p.1))/π:ℝ):ℂ)*Complex.Gamma (((x p.2-x p.1:ℝ):ℂ)*Complex.I+1)*
          Complex.Gamma (-((x p.2-x p.1:ℝ):ℂ)*Complex.I+1) := by ring
    _ = _ := sinh_mul_shiftedGamma_pair _

end HalfSpaceKPZ.Polymer
