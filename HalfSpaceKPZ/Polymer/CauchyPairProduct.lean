module

public import HalfSpaceKPZ.Polymer.CauchyDeterminant
public import HalfSpaceKPZ.Polymer.WhittakerSklyaninVandermonde

/-! # Pair-product formulas for the rational and trigonometric Cauchy determinants -/

public section

open Finset Matrix Real

namespace HalfSpaceKPZ.Polymer

private theorem prod_pair_coordinate_factors {M : Type*} [CommMonoid M] {n : ℕ}
    (A : Fin (n+1) → M) :
    (∏ p ∈ spectrumPairs (n+1), A p.1*A p.2) = (∏ j, A j)^n := by
  have hSwap : (∏ p ∈ spectrumPairs (n+1), A p.2) =
      ∏ p ∈ (univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun p ↦ p.2 < p.1), A p.1 := by
    apply prod_nbij' Prod.swap Prod.swap
    · intro p hp; simpa [spectrumPairs] using hp
    · intro p hp; simpa [spectrumPairs] using hp
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  have hLower :
      (∏ p ∈ (univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun p ↦ p.2 < p.1), A p.1) =
        ∏ i : Fin (n+1), ∏ _ ∈ Iio i, A i := by
    apply prod_finset_product _ univ Iio
    intro p
    simp
  rw [prod_mul_distrib,hSwap,hLower,prod_spectrumPairs_eq_iterated,← prod_mul_distrib,← prod_pow]
  apply prod_congr rfl
  intro i _
  change (∏ _ ∈ Ioi i, A i)*(∏ _ ∈ Iio i, A i) = A i^n
  rw [prod_const,prod_const,← pow_add,Fin.card_Ioi,Fin.card_Iio]
  congr 1
  omega

/-- The rational Cauchy determinant in pair-product coordinates. -/
theorem det_cauchy_eq_pairProduct {K : Type*} [Field K] {n : ℕ}
    (x y : Fin (n+1) → K) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (Matrix.of fun i j ↦ (x i-y j)⁻¹).det =
      ((∏ p ∈ spectrumPairs (n+1), (x p.2-x p.1)) *
        (∏ p ∈ spectrumPairs (n+1), (y p.1-y p.2))) /
      (∏ i, ∏ j, (x i-y j)) := by
  have hPair : (∏ j, ∏ k ∈ univ.erase j, (y j-y k)) =
      (∏ p ∈ spectrumPairs (n+1), (y p.2-y p.1))*(∏ p ∈ spectrumPairs (n+1), (y p.1-y p.2)) := by
    let f (p : Fin (n+1) × Fin (n+1)) := if p.1 = p.2 then 1 else y p.1-y p.2
    have hF (i : Fin (n+1)) : f (i,i) = 1 := by simp [f]
    have hf := prod_all_pairs_eq_prod_spectrumPairs f hF
    rw [Fintype.prod_prod_type] at hf
    have h₁ (i : Fin (n+1)) : (∏ j, f (i,j)) = ∏ j ∈ univ.erase i, (y i-y j) := by
      rw [← prod_erase_mul univ (fun j ↦ f (i,j)) (mem_univ i),hF,mul_one]
      apply prod_congr rfl
      intro j hj
      simp only [f,ite_eq_right (mem_erase.mp hj).1.symm]
    simp_rw [h₁] at hf
    rw [hf,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hp' : p.1 < p.2 := by simpa [spectrumPairs] using hp
    simp [f,Prod.swap,hp'.ne,hp'.ne.symm,mul_comm]
  rw [det_cauchy_eq_vandermonde x y hy hxy,hPair,Matrix.det_vandermonde,Matrix.det_vandermonde,
    ← prod_spectrumPairs_eq_iterated (fun p ↦ x p.2-x p.1),
    ← prod_spectrumPairs_eq_iterated (fun p ↦ y p.2-y p.1)]
  have h : (∏ p ∈ spectrumPairs (n+1), (y p.2-y p.1)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro p hp
    exact sub_ne_zero.mpr (Function.Injective.ne hy (show p.1 < p.2 by simpa [spectrumPairs] using hp).ne.symm)
  rw [show (∏ p ∈ spectrumPairs (n+1), (x p.2-x p.1)) *
      ((∏ p ∈ spectrumPairs (n+1), (y p.2-y p.1))*(∏ p ∈ spectrumPairs (n+1), (y p.1-y p.2))) =
      (∏ p ∈ spectrumPairs (n+1), (y p.2-y p.1))*
        ((∏ p ∈ spectrumPairs (n+1), (x p.2-x p.1))*(∏ p ∈ spectrumPairs (n+1), (y p.1-y p.2))) by ac_rfl,
    mul_div_mul_left _ _ h]

/-- A common symmetric coordinate factor cancels from the Cauchy
pair-product formula. -/
theorem det_factored_cauchy_eq_pairProduct {K : Type*} [Field K] {n : ℕ} {E : Type*}
    (T S : E → K) (F : E → E → K) (x y : Fin (n+1) → E)
    (hS : ∀ z, S z ≠ 0) (hT : ∀ z w, T z-T w = S z*S w*F z w)
    (hy : Function.Injective (T ∘ y)) (hxy : ∀ i j, T (x i) ≠ T (y j)) :
    (Matrix.of fun i j ↦ (F (x i) (y j))⁻¹).det =
      ((∏ p ∈ spectrumPairs (n+1), F (x p.2) (x p.1)) *
        (∏ p ∈ spectrumPairs (n+1), F (y p.1) (y p.2))) /
      (∏ i, ∏ j, F (x i) (y j)) := by
  let A := ∏ i, S (x i)
  let B := ∏ j, S (y j)
  let P := ∏ p ∈ spectrumPairs (n+1), F (x p.2) (x p.1)
  let Q := ∏ p ∈ spectrumPairs (n+1), F (y p.1) (y p.2)
  let R := ∏ i, ∏ j, F (x i) (y j)
  let M : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of fun i j ↦ (F (x i) (y j))⁻¹
  have hAx : A ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hS (x i)
  have hBy : B ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hS (y j)
  have hRow : (Matrix.of fun i j ↦ (T (x i)-T (y j))⁻¹).det = A⁻¹*B⁻¹*M.det := by
    simp_rw [hT,mul_inv,mul_assoc]
    have h₁ := Matrix.det_mul_column (fun i ↦ (S (x i))⁻¹)
      (Matrix.of fun i j ↦ (S (y j))⁻¹*(F (x i) (y j))⁻¹)
    have h₂ := Matrix.det_mul_row (fun j ↦ (S (y j))⁻¹) M
    simp only [Matrix.of_apply,M] at h₁ h₂
    rw [h₁,h₂,prod_inv_distrib,prod_inv_distrib]
  have hX : (∏ p ∈ spectrumPairs (n+1), (T (x p.2)-T (x p.1))) = A^n*P := by
    simp_rw [hT,mul_comm (S (x _)) (S (x _))]
    rw [prod_mul_distrib,prod_pair_coordinate_factors (fun i ↦ S (x i))]
  have hY : (∏ p ∈ spectrumPairs (n+1), (T (y p.1)-T (y p.2))) = B^n*Q := by
    simp_rw [hT]
    rw [prod_mul_distrib,prod_pair_coordinate_factors (fun i ↦ S (y i))]
  have hCross : (∏ i, ∏ j, (T (x i)-T (y j))) = A^(n+1)*B^(n+1)*R := by
    simp_rw [hT,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    simp only [← prod_pow,A,B,R]
  have he := det_cauchy_eq_pairProduct (T ∘ x) (T ∘ y) hy hxy
  simp only [Function.comp_apply] at he
  rw [hRow,hX,hY,hCross] at he
  change M.det = P*Q/R
  rw [show A^(n+1)*B^(n+1)*R = (A^n*B^n)*(A*B*R) by rw [pow_succ,pow_succ]; ac_rfl,
    show A^n*P*(B^n*Q) = (A^n*B^n)*(P*Q) by ac_rfl,
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hAx) (pow_ne_zero _ hBy)),← mul_inv] at he
  have h := mul_ne_zero hAx hBy
  calc
    M.det = (A*B)*((A*B)⁻¹*M.det) := by rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]
    _ = (A*B)*(P*Q/(A*B*R)) := by rw [he]
    _ = P*Q/R := by rw [← mul_div_assoc,mul_div_mul_left _ _ h]

/-- The trigonometric Cauchy determinant in sine pair-product coordinates. -/
theorem det_sin_cauchy_eq_pairProduct {n : ℕ} (x y : Fin (n+1) → ℂ)
    (hy : Function.Injective (fun j ↦ Complex.exp (2*(π:ℂ)*y j*Complex.I)))
    (hxy : ∀ i j, Complex.exp (2*(π:ℂ)*x i*Complex.I) ≠ Complex.exp (2*(π:ℂ)*y j*Complex.I)) :
    (Matrix.of fun i j ↦ (Complex.sin ((π:ℂ)*(x i-y j)))⁻¹).det =
      ((∏ p ∈ spectrumPairs (n+1), Complex.sin ((π:ℂ)*(x p.2-x p.1))) *
        (∏ p ∈ spectrumPairs (n+1), Complex.sin ((π:ℂ)*(y p.1-y p.2)))) /
      (∏ i, ∏ j, Complex.sin ((π:ℂ)*(x i-y j))) := by
  let T (z : ℂ) := Complex.exp (2*(π:ℂ)*z*Complex.I)
  let S (z : ℂ) := (1+Complex.I)*Complex.exp ((π:ℂ)*z*Complex.I)
  have hS (z : ℂ) : S z ≠ 0 := by
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro h
    have h₀ := congrArg Complex.re h
    norm_num [Complex.add_re] at h₀
  have hT (z w : ℂ) : T z-T w = S z*S w*Complex.sin ((π:ℂ)*(z-w)) := by
    unfold T S
    rw [← complex_sin_mul_exponential]
    have hI : (1+Complex.I)^2 = 2*Complex.I := by
      rw [add_sq,Complex.I_sq]
      ring
    have he : Complex.exp ((π:ℂ)*(z+w)*Complex.I) =
        Complex.exp ((π:ℂ)*z*Complex.I)*Complex.exp ((π:ℂ)*w*Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [he,← hI]
    ring
  exact det_factored_cauchy_eq_pairProduct T S _ x y hS hT hy hxy

end HalfSpaceKPZ.Polymer
