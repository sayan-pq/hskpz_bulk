module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-! # Finite interpolation identities for the mixed Barnes contour shifts -/

public section

open Finset Polynomial
open scoped Polynomial

namespace HalfSpaceKPZ.Polymer

private theorem coeff_eq_sum_eval_div_nodeDifferences {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (v : ι → F) (hv : Function.Injective v) (P : F[X]) {m : ℕ}
    (hm : Fintype.card ι = m+1) (hP : P.natDegree ≤ m) :
    P.coeff m = ∑ i, P.eval (v i)/(∏ j ∈ univ.erase i, (v i-v j)) := by
  have hDeg : P.degree < #((univ : Finset ι)) := by
    rw [Finset.card_univ,hm]
    exact P.degree_le_natDegree.trans_lt (by exact_mod_cast hP.trans_lt (Nat.lt_succ_self _))
  have hI := Lagrange.eq_interpolate hv.injOn hDeg
  conv_lhs => rw [hI,Lagrange.interpolate_apply,finsetSum_coeff]
  refine sum_congr rfl fun i hi ↦ ?_
  have hBasis : (Lagrange.basis (univ : Finset ι) v i).natDegree = m := by
    rw [Lagrange.natDegree_basis hv.injOn hi,Finset.card_univ,hm,Nat.add_sub_cancel]
  rw [coeff_C_mul,← hBasis,← leadingCoeff,Lagrange.leadingCoeff_basis hv.injOn hi,div_eq_mul_inv]

private theorem prod_erase_eq_prod_except {M ι : Type*} [CommMonoid M] [Fintype ι] [DecidableEq ι]
    (i : ι) (f : ι → M) : (∏ j ∈ univ.erase i, f j) = ∏ j, if j=i then 1 else f j := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  simp only [ite_true,mul_one]
  apply prod_congr rfl
  intro j hj
  rw [ite_eq_right (mem_erase.mp hj).1]

private theorem augmentedNodeDifference_none {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (t : ι → F) (A : F) :
    (∏ j ∈ (univ : Finset (Option ι)).erase none, (A-Option.elim' A t j)) = ∏ j, (A-t j) := by
  rw [prod_erase_eq_prod_except,Fintype.prod_option]
  simp

private theorem augmentedNodeDifference_some {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (t : ι → F) (A : F) (i : ι) :
    (∏ j ∈ (univ : Finset (Option ι)).erase (some i), (t i-Option.elim' A t j)) =
      (t i-A)*∏ j ∈ univ.erase i, (t i-t j) := by
  rw [prod_erase_eq_prod_except,Fintype.prod_option,prod_erase_eq_prod_except i]
  simp

private theorem sum_augmented_node_coeff {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (t : ι → F) (ht : Function.Injective t) (A : F) (hA : ∀ i, t i ≠ A) (P : F[X])
    (hP : P.natDegree ≤ Fintype.card ι) :
    P.coeff (Fintype.card ι) = P.eval A/(∏ j, (A-t j)) +
      ∑ i, P.eval (t i)/((t i-A)*∏ j ∈ univ.erase i, (t i-t j)) := by
  let u := Option.elim' A t
  have hu : Function.Injective u := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact ((hA _).symm h).elim
    · exact ((hA _) h).elim
    · exact congrArg some (ht h)
  have h := coeff_eq_sum_eval_div_nodeDifferences u hu P Fintype.card_option hP
  rw [h,Fintype.sum_option]
  change _ = _
  simp only [u,Option.elim'_none,Option.elim'_some,augmentedNodeDifference_none,augmentedNodeDifference_some]

private theorem prod_linear_coeff_top {F ι : Type*} [Field F] [Fintype ι] (v : ι → F) :
    (∏ i, (X-C (v i))).coeff (Fintype.card ι) = 1 := by
  have hM : (∏ i, (X-C (v i))).Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  have hDegree : (∏ i, (X-C (v i))).natDegree = Fintype.card ι := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp
  simpa only [hDegree] using hM.coeff_natDegree

/-- The shifted mixed Barnes weights add up by interpolating in the
squared spectral coordinates and adding the extra node `A²`. -/
theorem mixedBarnes_shiftedPolynomial_sum {F : Type*} [Field F] {m : ℕ} (t β : Fin m → F) (A : F)
    (ht : Function.Injective (fun j ↦ (t j)^2)) (hA : ∀ j, (t j)^2 ≠ A^2) :
    (∑ i, ((∏ k, ((t i)^2-(β k)^2))*(∏ j ∈ univ.erase i, (A^2-(t j)^2)))/
      (∏ j ∈ univ.erase i, ((t i)^2-(t j)^2))) =
      (∏ k, (A^2-(β k)^2)) - ∏ j, (A^2-(t j)^2) := by
  let Q : F[X] := ∏ i, (X-C ((β i)^2))
  let T := ∏ j, (A^2-(t j)^2)
  have hDeg : Q.natDegree = Fintype.card (Fin m) := by
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp only [natDegree_X_sub_C]
    simp
  have hCoeff : Q.coeff (Fintype.card (Fin m)) = 1 := prod_linear_coeff_top _
  have hEval (z : F) : Q.eval z = ∏ k, (z-(β k)^2) := by simp [Q,eval_prod]
  have h := sum_augmented_node_coeff _ ht (A^2) hA Q hDeg.le
  rw [hCoeff] at h
  have hT : T ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hA i).symm
  have hStep (i : Fin m) : T*(Q.eval ((t i)^2)/(((t i)^2-A^2)*∏ j ∈ univ.erase i, ((t i)^2-(t j)^2))) =
      -(Q.eval ((t i)^2)*(∏ j ∈ univ.erase i, (A^2-(t j)^2))/
      (∏ j ∈ univ.erase i, ((t i)^2-(t j)^2))) := by
    unfold T
    rw [← prod_erase_mul _ _ (mem_univ i),show (t i)^2-A^2 = -(A^2-(t i)^2) by ring]
    have hn : (∏ j ∈ univ.erase i, ((t i)^2-(t j)^2)) ≠ 0 := prod_ne_zero_iff.mpr
      fun j hj ↦ sub_ne_zero.mpr (fun h ↦ (mem_erase.mp hj).1 (ht h).symm)
    field_simp [sub_ne_zero.mpr ((hA i).symm),hn]
  have h' := congrArg (T * ·) h
  change T*1 = T*(Q.eval (A^2)/T+
    ∑ i, Q.eval ((t i)^2)/(((t i)^2-A^2)*∏ j ∈ univ.erase i, ((t i)^2-(t j)^2))) at h'
  have hCancel : T*(Q.eval (A^2)/T) = Q.eval (A^2) := by rw [← mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ hT]
  rw [mul_one,mul_add,hCancel,mul_sum] at h'
  simp_rw [hStep,hEval] at h'
  rw [sum_neg_distrib] at h'
  linear_combination h'

/-- The unshifted mixed Barnes weights add up by interpolation at the
spectral coordinates and `-A`. One extra degree is allowed for the companion
integral by subtracting the monic polynomial of those nodes. -/
theorem mixedBarnes_unshiftedPolynomial_sum {F : Type*} [Field F] {m : ℕ} (t : Fin m → F) (A : F)
    (ht : Function.Injective t) (hA : ∀ j, t j ≠ -A) (P : F[X]) (hDegree : P.natDegree ≤ m+1) :
    (∑ i, P.eval (t i)*(A-t i)*(∏ j ∈ univ.erase i, (A^2-(t j)^2))/
      (∏ j ∈ univ.erase i, (t i-t j))) =
      (∏ j, (A^2-(t j)^2))*(P.coeff m+P.coeff (m+1)*((∑ j, t j)-A)) -
        (-1:F)^m*P.eval (-A)*(∏ j, (A-t j)) := by
  let u := Option.elim' (-A) t
  let Z : F[X] := ∏ i, (X-C (u i))
  let T := ∏ j, (A^2-(t j)^2)
  let H := ∏ j, (A+t j)
  let Q := P-C (P.coeff (m+1))*Z
  have hZD : Z.natDegree = m+1 := by
    unfold Z
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp
  have hZT : Z.coeff (m+1) = 1 := by
    have h := prod_linear_coeff_top u
    simpa only [Fintype.card_option,Fintype.card_fin] using h
  have hZP : Z.coeff m = -((∑ j, t j)-A) := by
    have h := prod_X_sub_C_coeff_card_pred (univ : Finset (Option (Fin m))) u (by simp)
    simpa only [Finset.card_univ,Fintype.card_option,Fintype.card_fin,Nat.add_sub_cancel,Fintype.sum_option,
      Z,u,Option.elim'_none,Option.elim'_some,show -A+∑ j, t j = (∑ j, t j)-A by ring] using h
  have hQD : Q.natDegree ≤ m := by
    have hD : Q.natDegree ≤ m+1 := by
      simpa only [Q,max_self] using natDegree_sub_le_of_le hDegree
        ((natDegree_C_mul_le (P.coeff (m+1)) Z).trans hZD.le)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    by_cases h : k=m+1
    · subst k
      simp only [Q,coeff_sub,coeff_C_mul,hZT,mul_one,sub_self]
    · exact coeff_eq_zero_of_natDegree_lt (hD.trans_lt (by omega))
  have hZ0 (i : Option (Fin m)) : Z.eval (u i) = 0 := by
    unfold Z
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by rw [eval_sub,eval_X,eval_C,sub_self])
  have hQ (i : Option (Fin m)) : Q.eval (u i) = P.eval (u i) := by
    simp only [Q,eval_sub,eval_mul,eval_C,hZ0,mul_zero,sub_zero]
  have hQc : Q.coeff m = P.coeff m+P.coeff (m+1)*((∑ j, t j)-A) := by
    simp only [Q,coeff_sub,coeff_C_mul,hZP,mul_neg,sub_neg_eq_add]
  have h := sum_augmented_node_coeff t ht (-A) hA Q (by simpa only [Fintype.card_fin] using hQD)
  have hQ₀ : Q.eval (-A) = P.eval (-A) := hQ none
  have hQt (i : Fin m) : Q.eval (t i) = P.eval (t i) := hQ (some i)
  simp only [Fintype.card_fin,hQc,hQ₀,hQt,sub_neg_eq_add] at h
  have hStep (i : Fin m) : T*(P.eval (t i)/((t i+A)*∏ j ∈ univ.erase i, (t i-t j))) =
      P.eval (t i)*(A-t i)*(∏ j ∈ univ.erase i, (A^2-(t j)^2))/
        (∏ j ∈ univ.erase i, (t i-t j)) := by
    unfold T
    rw [← prod_erase_mul _ _ (mem_univ i),show A^2-(t i)^2 = (A-t i)*(t i+A) by ring]
    have h₁ : t i+A ≠ 0 := fun h ↦ hA i (eq_neg_of_add_eq_zero_left h)
    have h₂ : (∏ j ∈ univ.erase i, (t i-t j)) ≠ 0 := prod_ne_zero_iff.mpr
      fun j hj ↦ sub_ne_zero.mpr (fun h ↦ (mem_erase.mp hj).1 (ht h).symm)
    field_simp [h₁,h₂]
  have hNeg : (∏ j, (-A-t j)) = (-1:F)^m*H := by
    simp_rw [show ∀ j, -A-t j = (-1:F)*(A+t j) from fun _ ↦ by ring]
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,H]
  have hT : T = (∏ j, (A-t j))*H := by
    unfold T H
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ by ring
  have hH : H ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ fun h ↦ hA i (eq_neg_of_add_eq_zero_right h)
  have hLast : T*(P.eval (-A)/(∏ j, (-A-t j))) = (-1:F)^m*P.eval (-A)*(∏ j, (A-t j)) := by
    rw [hNeg,hT]
    have hSign : (-1:F)^m*(-1:F)^m = 1 := by
      rw [← pow_add,show m+m = 2*m by omega,pow_mul]
      norm_num
    field_simp [pow_ne_zero _ (by norm_num : (-1:F) ≠ 0),hH]
    rw [pow_two,hSign,mul_one]
  have h' := congrArg (T * ·) h
  simp only [mul_add,mul_sum,hLast,hStep] at h'
  change _ = T * _ - _
  linear_combination -h'

private noncomputable def descendingRootPolynomial {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) : F[X] :=
  C ((-1:F)^m)*(∏ i, (X-C (a i)))

private theorem descendingRootPolynomial_natDegree_le {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) :
    (descendingRootPolynomial a).natDegree ≤ m := by
  unfold descendingRootPolynomial
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

private theorem descendingRootPolynomial_coeff_top {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) :
    (descendingRootPolynomial a).coeff m = (-1:F)^m := by
  unfold descendingRootPolynomial
  have h : (∏ i, (X-C (a i))).coeff m = 1 := by
    simpa only [Fintype.card_fin] using prod_linear_coeff_top a
  rw [coeff_C_mul,h,mul_one]

private theorem descendingRootPolynomial_coeff_pred {F : Type*} [Field F] {m : ℕ} (a : Fin (m+1) → F) :
    (descendingRootPolynomial a).coeff m = (-1:F)^m*(∑ i, a i) := by
  unfold descendingRootPolynomial
  have hCoeff : (∏ i, (X-C (a i))).coeff m = -∑ i, a i := by
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel] using
      prod_X_sub_C_coeff_card_pred (univ : Finset (Fin (m+1))) a (by simp)
  rw [coeff_C_mul,hCoeff,pow_succ]
  ring

private theorem eval_descendingRootPolynomial {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) (z : F) :
    (descendingRootPolynomial a).eval z = ∏ i, (a i-z) := by
  unfold descendingRootPolynomial
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  simp_rw [show ∀ i, a i-z = (-1:F)*(z-a i) from fun _ ↦ by ring]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

/-- The unshifted weight sum for the companion with a total Gamma
denominator. The extra negative shape contributes the remaining total
spectral factor. -/
theorem mixedBarnes_unshiftedShape_sum_companion {F : Type*} [Field F] {m : ℕ}
    (t : Fin m → F) (a : Fin (m+1) → F) (A : F) (ht : Function.Injective t) (hA : ∀ j, t j ≠ -A) :
    (∑ i, (∏ k, (a k-t i))*(A-t i)*(∏ j ∈ univ.erase i, (A^2-(t j)^2))/
      (∏ j ∈ univ.erase i, (t i-t j))) =
      (-1:F)^m*((A+(∑ k, a k)-(∑ j, t j))*(∏ j, (A^2-(t j)^2))-
        (∏ k, (a k+A))*(∏ j, (A-t j))) := by
  have h := mixedBarnes_unshiftedPolynomial_sum t A ht hA (descendingRootPolynomial a)
    (descendingRootPolynomial_natDegree_le a)
  simp only [eval_descendingRootPolynomial,descendingRootPolynomial_coeff_top,descendingRootPolynomial_coeff_pred,
    sub_neg_eq_add] at h
  rw [h,pow_succ]
  ring

end HalfSpaceKPZ.Polymer
