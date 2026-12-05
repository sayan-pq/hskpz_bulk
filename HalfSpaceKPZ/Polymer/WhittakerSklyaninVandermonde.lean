module

public import HalfSpaceKPZ.Polymer.WhittakerSklyaninWeight
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Two Vandermonde determinants in the Sklyanin measure -/

public section

open Finset Real MeasureTheory
open scoped ComplexConjugate ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Strictly increasing pairs of spectral indices. -/
@[expose] def spectrumPairs (d : ℕ) : Finset (Fin d × Fin d) :=
  univ.filter fun p ↦ p.1 < p.2

/-- Regroup the ordered off-diagonal factors into increasing pairs. -/
@[to_additive]
theorem prod_all_pairs_eq_prod_spectrumPairs {d : ℕ} {M : Type*} [CommMonoid M]
    (F : Fin d × Fin d → M) (hF : ∀ i, F (i,i) = 1) :
    (∏ p, F p) = ∏ p ∈ spectrumPairs d, F p * F p.swap := by
  have hswap :
      (∏ p ∈ (univ : Finset (Fin d × Fin d)) with p.2 < p.1, F p) =
        ∏ p ∈ spectrumPairs d, F p.swap := by
    apply prod_nbij' Prod.swap Prod.swap
    · intro p hp
      simpa [spectrumPairs] using hp
    · intro p hp
      simpa [spectrumPairs] using hp
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  rw [← prod_filter_mul_prod_filter_not univ (fun p : Fin d × Fin d ↦ p.1 < p.2),
    ← show spectrumPairs d = _ from rfl,prod_mul_distrib,← hswap]
  congr 1
  have he : (univ.filter (fun p : Fin d × Fin d ↦ ¬p.1 < p.2)).filter
      (fun p ↦ p.2 < p.1) = univ.filter (fun p : Fin d × Fin d ↦ p.2 < p.1) := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun hp ↦ not_lt.mpr hp.le
  rw [← he]
  symm
  apply prod_filter_of_ne
  rintro ⟨i,j⟩ hp hne
  have h : j ≤ i := not_lt.mp (mem_filter.mp hp).2
  rcases h.lt_or_eq with h | rfl
  · exact h
  · exact (hne (hF j)).elim

/-- Index increasing pairs by the first coordinate and its upper interval. -/
theorem prod_spectrumPairs_eq_iterated {d : ℕ} {M : Type*} [CommMonoid M]
    (F : Fin d × Fin d → M) :
    (∏ p ∈ spectrumPairs d, F p) = ∏ i : Fin d, ∏ j ∈ Ioi i, F (i,j) := by
  apply prod_finset_product (spectrumPairs d) univ Ioi
  intro p
  simp [spectrumPairs]

private theorem inv_norm_Gamma_sub_imag_swap {d : ℕ} (ξ : Fin d → ℝ) (i j : Fin d) :
    ‖Complex.Gamma (((ξ i-ξ j:ℝ):ℂ)*Complex.I)‖⁻¹ =
      ‖Complex.Gamma (((ξ j-ξ i:ℝ):ℂ)*Complex.I)‖⁻¹ := by
  have he : (((ξ i-ξ j:ℝ):ℂ)*Complex.I) = conj (((ξ j-ξ i:ℝ):ℂ)*Complex.I) := by
    rw [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,← neg_mul,← Complex.ofReal_neg,neg_sub]
  rw [he,Complex.Gamma_conj,Complex.norm_conj]

/-- Pairing opposite Gamma factors expresses the Sklyanin weight as a product
over the strictly ordered pairs of spectral coordinates. -/
theorem whittakerSklyanin_ordered_gamma_product {d : ℕ} (ξ : Fin d → ℝ) :
    (∏ p : Fin d × Fin d, if p.1 = p.2 then 1 else
      ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹) =
      ∏ p ∈ spectrumPairs d, (ξ p.2-ξ p.1)*sinh (π*(ξ p.2-ξ p.1))/π := by
  rw [prod_all_pairs_eq_prod_spectrumPairs _ (by intro i; simp)]
  apply prod_congr rfl
  intro p hp
  have hp' := (mem_filter.mp hp).2
  simp only [Prod.swap,ite_eq_right hp'.ne,ite_eq_right hp'.ne.symm]
  rw [inv_norm_Gamma_sub_imag_swap ξ p.1 p.2,← pow_two,sq_inv_norm_Gamma_pureImag_eq]

theorem sum_spectrumPairs_coordinates {n : ℕ} (ξ : Fin (n+1) → ℝ) :
    (∑ p ∈ spectrumPairs (n+1), (ξ p.1+ξ p.2)) = (n:ℝ)*∑ i, ξ i := by
  let F (p : Fin (n+1) × Fin (n+1)) := if p.1 = p.2 then 0 else ξ p.1+ξ p.2
  have hF (i : Fin (n+1)) : F (i,i) = 0 := by simp [F]
  have hP := sum_all_pairs_eq_sum_spectrumPairs F hF
  have hS : (∑ p ∈ spectrumPairs (n+1), (F p+F p.swap)) =
      2*∑ p ∈ spectrumPairs (n+1), (ξ p.1+ξ p.2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    have h := (mem_filter.mp hp).2
    simp only [F,Prod.swap,ite_eq_right h.ne,ite_eq_right h.ne.symm]
    ring
  have hA : (∑ p, F p) = 2*((n:ℝ)*∑ i, ξ i) := by
    have hPoint (p : Fin (n+1) × Fin (n+1)) :
        F p = ξ p.1+ξ p.2-(if p.1 = p.2 then 2*ξ p.1 else 0) := by
      by_cases h : p.1 = p.2
      · simp only [F,h,ite_true]; ring
      · simp [F,h]
    simp_rw [hPoint]
    rw [sum_sub_distrib,sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type_right,
      Fintype.sum_prod_type]
    have hDiag (i : Fin (n+1)) : (∑ j : Fin (n+1), if i = j then 2*ξ i else 0) = 2*ξ i := by
      simp
    simp_rw [hDiag]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      ← mul_sum]
    ring
  rw [hS,hA] at hP
  linarith only [hP]

private theorem sinh_sub_eq_exp_difference (v w : ℝ) :
    sinh (π*(w-v)) =
      (exp (2*π*w)-exp (2*π*v))*exp (-π*(v+w))/2 := by
  rw [sinh_eq,sub_mul,← exp_add,← exp_add]
  congr 2 <;> congr 1 <;> ring

/-- The exact Sklyanin weight is the product of two Vandermonde
determinants, with the common exponential and the pair normalization. -/
theorem whittakerSklyanin_weight_vandermonde {n : ℕ} (ξ : Fin (n+1) → ℝ) :
    (∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
      ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹) =
      (Matrix.vandermonde ξ).det * (Matrix.vandermonde (fun i ↦ exp (2*π*ξ i))).det *
        exp (-π*(n:ℝ)*∑ i, ξ i)/(2*π)^(spectrumPairs (n+1)).card := by
  rw [whittakerSklyanin_ordered_gamma_product]
  have hFactor (p : Fin (n+1) × Fin (n+1)) :
      (ξ p.2-ξ p.1)*sinh (π*(ξ p.2-ξ p.1))/π =
        ((ξ p.2-ξ p.1)*(exp (2*π*ξ p.2)-exp (2*π*ξ p.1))*exp (-π*(ξ p.1+ξ p.2)))/(2*π) := by
    rw [sinh_sub_eq_exp_difference]
    ring
  simp_rw [hFactor]
  rw [prod_div_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,← exp_sum,← mul_sum,
    sum_spectrumPairs_coordinates,Matrix.det_vandermonde,Matrix.det_vandermonde]
  rw [prod_spectrumPairs_eq_iterated,prod_spectrumPairs_eq_iterated]
  ring_nf

/-- The alternating hyperbolic-sine factor in the Sklyanin density. -/
@[expose] noncomputable def whittakerSklyaninSinhFactor {d : ℕ} (ξ : Fin d → ℝ) : ℝ :=
  ∏ p ∈ spectrumPairs d, sinh (π*(ξ p.2-ξ p.1))/π

theorem continuous_whittakerSklyaninSinhFactor (d : ℕ) :
    Continuous (whittakerSklyaninSinhFactor (d := d)) := by
  unfold whittakerSklyaninSinhFactor
  apply continuous_finsetProd
  intro p _
  exact (continuous_sinh.comp (continuous_const.mul ((continuous_apply p.2).sub (continuous_apply p.1)))).div_const π

theorem whittakerSklyaninSinhFactor_eq_vandermonde {n : ℕ} (ξ : Fin (n+1) → ℝ) :
    whittakerSklyaninSinhFactor ξ = (Matrix.vandermonde (fun i ↦ exp (2*π*ξ i))).det *
      exp (-π*(n:ℝ)*∑ i, ξ i)/(2*π)^(spectrumPairs (n+1)).card := by
  unfold whittakerSklyaninSinhFactor
  have hF (p : Fin (n+1) × Fin (n+1)) : sinh (π*(ξ p.2-ξ p.1))/π =
      (exp (2*π*ξ p.2)-exp (2*π*ξ p.1))*exp (-π*(ξ p.1+ξ p.2))/(2*π) := by
    rw [sinh_sub_eq_exp_difference]
    ring
  simp_rw [hF]
  rw [prod_div_distrib,prod_mul_distrib,prod_const,← exp_sum,← mul_sum,
    sum_spectrumPairs_coordinates,Matrix.det_vandermonde,prod_spectrumPairs_eq_iterated]
  ring_nf

/-- Relabeling the spectrum multiplies the hyperbolic-sine factor by the
sign of the permutation. -/
theorem whittakerSklyaninSinhFactor_comp_perm {n : ℕ} (ξ : Fin (n+1) → ℝ)
    (σ : Equiv.Perm (Fin (n+1))) :
    whittakerSklyaninSinhFactor (ξ ∘ σ) = ((Equiv.Perm.sign σ:ℤ):ℝ)*whittakerSklyaninSinhFactor ξ := by
  rw [whittakerSklyaninSinhFactor_eq_vandermonde,whittakerSklyaninSinhFactor_eq_vandermonde]
  have hDet : Matrix.vandermonde (fun i ↦ exp (2*π*(ξ ∘ σ) i)) =
      (Matrix.vandermonde (fun i ↦ exp (2*π*ξ i))).submatrix σ id := by
    ext i j
    rfl
  rw [hDet,Matrix.det_permute]
  simp only [Function.comp_apply,Equiv.sum_comp σ ξ]
  ring

/-- The two alternating factors multiply to the unnormalized positive
Sklyanin density. -/
theorem whittakerSklyanin_ordered_gamma_product_eq_mul_sinh {n : ℕ} (ξ : Fin (n+1) → ℝ) :
    (∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
      ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹) =
      (Matrix.vandermonde ξ).det*whittakerSklyaninSinhFactor ξ := by
  rw [whittakerSklyanin_ordered_gamma_product,Matrix.det_vandermonde,
    ← prod_spectrumPairs_eq_iterated (fun p ↦ ξ p.2-ξ p.1),whittakerSklyaninSinhFactor,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  ring

end HalfSpaceKPZ.Polymer
