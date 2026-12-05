module

public import HalfSpaceKPZ.Polymer.WhittakerRectangularBarnes
public import HalfSpaceKPZ.Polymer.WhittakerBarnesODE

/-! # Shape recurrences for the rectangular Barnes moment determinant -/

public section

open Filter Finset Matrix MeasureTheory Polynomial Real
open scoped Polynomial

namespace HalfSpaceKPZ.Polymer

private noncomputable def rectangularMomentMatrix {n : ℕ} (a b : Fin (n+2) → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ whittakerBarnesMomentAt a b j.val 0 (whittakerBarnesRotation i) 0

private theorem rectangularMomentMatrix_eq {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    whittakerRectangularBarnesIntegral a b =
      (rectangularMomentMatrix a b).det / (2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card := by
  rw [whittakerRectangularBarnesIntegral_eq_moment_minor a b ha hb]
  have h (i : Fin (n+1)) : whittakerBarnesRotation i.succ+π = whittakerBarnesRotation i := by
    simp only [whittakerBarnesRotation,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    ring
  simp only [rectangularMomentMatrix,h]

private theorem rectangularRoot_degree {d : ℕ} (c : Fin d → ℝ) :
    (whittakerBarnesRootPolynomial c).natDegree = d := by
  rw [whittakerBarnesRootPolynomial,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

private theorem rectangularRoot_coeff_top {d : ℕ} (c : Fin d → ℝ) :
    (whittakerBarnesRootPolynomial c).coeff d = 1 := by
  have h : (whittakerBarnesRootPolynomial c).Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  simpa only [rectangularRoot_degree] using h.coeff_natDegree

private theorem rectangularRoot_coeff_pred {n : ℕ} (c : Fin (n+2) → ℝ) :
    (whittakerBarnesRootPolynomial c).coeff (n+1) = -∑ i, (c i:ℂ) := by
  simpa only [whittakerBarnesRootPolynomial,Finset.card_univ,Fintype.card_fin,
    show n+2-1 = n+1 by omega] using
    prod_X_sub_C_coeff_card_pred (univ : Finset (Fin (n+2))) (fun i ↦ (c i:ℂ)) (by simp)

private theorem eval_rectangularRoot {d : ℕ} (c : Fin d → ℝ) (z : ℂ) :
    (whittakerBarnesRootPolynomial c).eval z = ∏ i, (z-(c i:ℂ)) := by simp [whittakerBarnesRootPolynomial,eval_prod]

private noncomputable def rectangularBarnesPolynomial {n : ℕ} (a b : Fin (n+2) → ℝ) : ℂ[X] :=
  C ((∑ i, (a i:ℂ)) + ∑ i, (b i:ℂ))⁻¹ *
    (whittakerBarnesRootPolynomial (fun i ↦ -a i) - whittakerBarnesRootPolynomial b)

private theorem rectangularBarnesPolynomial_degree_le {n : ℕ} (a b : Fin (n+2) → ℝ) :
    (rectangularBarnesPolynomial a b).natDegree ≤ n+1 := by
  have hD := natDegree_sub_le_of_le (rectangularRoot_degree (fun i ↦ -a i)).le (rectangularRoot_degree b).le
  unfold rectangularBarnesPolynomial
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases h : j = n+2
  · subst j
    rw [coeff_sub,rectangularRoot_coeff_top,rectangularRoot_coeff_top,sub_self]
  · exact coeff_eq_zero_of_natDegree_lt (hD.trans_lt (by omega))

private theorem rectangularBarnesPolynomial_coeff_top {n : ℕ} (a b : Fin (n+2) → ℝ)
    (hS : (∑ i, (a i:ℂ)) + ∑ i, (b i:ℂ) ≠ 0) :
    (rectangularBarnesPolynomial a b).coeff (n+1) = 1 := by
  simp only [rectangularBarnesPolynomial,coeff_C_mul,coeff_sub,rectangularRoot_coeff_pred,
    Complex.ofReal_neg,sum_neg_distrib,neg_neg,sub_neg_eq_add]
  exact inv_mul_cancel₀ hS

private theorem sum_shapes_ne_zero {n : ℕ} {a b : Fin (n+2) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : (∑ i, (a i:ℂ)) + ∑ i, (b i:ℂ) ≠ 0 := by
  have hA : 0 < ∑ i, a i := sum_pos (fun i _ ↦ ha i) univ_nonempty
  have hB : 0 < ∑ i, b i := sum_pos (fun i _ ↦ hb i) univ_nonempty
  exact_mod_cast (add_pos hA hB).ne'

private theorem eval_rectangularBarnesPolynomial_right {n : ℕ} (a b : Fin (n+2) → ℝ) (j : Fin (n+2)) :
    (rectangularBarnesPolynomial a b).eval (b j:ℂ) =
      (∏ i, ((a i:ℂ)+(b j:ℂ))) / ((∑ i, (a i:ℂ)) + ∑ i, (b i:ℂ)) := by
  have hZero : (∏ i, ((b j:ℂ)-(b i:ℂ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (b j:ℂ))
  rw [rectangularBarnesPolynomial,eval_mul,eval_C,eval_sub,eval_rectangularRoot,eval_rectangularRoot,
    hZero,sub_zero,div_eq_mul_inv,mul_comm]
  simp only [Complex.ofReal_neg,sub_neg_eq_add,add_comm]

private theorem eval_rectangularBarnesPolynomial_left {n : ℕ} (a b : Fin (n+2) → ℝ) (j : Fin (n+2)) :
    (rectangularBarnesPolynomial a b).eval (-(a j:ℂ)) = (-1:ℂ)^(n+1)*
      ((∏ i, ((a j:ℂ)+(b i:ℂ))) / ((∑ i, (a i:ℂ)) + ∑ i, (b i:ℂ))) := by
  have hZero : (∏ i, (-(a j:ℂ)-((-a i:ℝ):ℂ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by push_cast; ring)
  rw [rectangularBarnesPolynomial,eval_mul,eval_C,eval_sub,eval_rectangularRoot,eval_rectangularRoot,
    hZero,zero_sub]
  have hProd : (∏ i, (-(a j:ℂ)-(b i:ℂ))) = (-1:ℂ)^(n+2)*∏ i, ((a j:ℂ)+(b i:ℂ)) := by
    simp_rw [show ∀ i, -(a j:ℂ)-(b i:ℂ) = (-1:ℂ)*((a j:ℂ)+(b i:ℂ)) from fun i ↦ by ring]
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [hProd,pow_succ,div_eq_mul_inv]
  ring

private theorem exp_rectangularRotation {n : ℕ} (j : Fin (n+1)) :
    Complex.exp ((whittakerBarnesRotation j:ℂ)*Complex.I) = (-1:ℂ)^n := by
  unfold whittakerBarnesRotation
  push_cast
  rw [show (π:ℂ)*(↑n-2*↑j.val)*Complex.I = (n:ℂ)*((π:ℂ)*Complex.I)-
    (j.val:ℂ)*(2*(π:ℂ)*Complex.I) by ring,Complex.exp_sub,Complex.exp_natCast_mul,
    Complex.exp_natCast_mul,Complex.exp_pi_mul_I,Complex.exp_two_pi_mul_I,one_pow,div_one]

private theorem integral_rectangularRoot_eq {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (j : Fin (n+1)) :
    (∫ y : ℝ, (whittakerBarnesRootPolynomial (fun i ↦ -a i)).eval ((y:ℂ)*Complex.I)*
      whittakerBarnesIntegrand a b 0 0 (whittakerBarnesRotation j) ((y:ℂ)*Complex.I)) =
    ∫ y : ℝ, (whittakerBarnesRootPolynomial b).eval ((y:ℂ)*Complex.I)*
      whittakerBarnesIntegrand a b 0 0 (whittakerBarnesRotation j) ((y:ℂ)*Complex.I) := by
  let θ := whittakerBarnesRotation j
  have hθ : |θ| ≤ (n+1:ℕ)*π := (abs_whittakerBarnesRotation_le j).trans (by push_cast; linarith [pi_pos])
  have hShift := whittakerBarnesMomentAt_add_one_eq a b 0 θ ha hb hθ
  have hPhase : Complex.exp ((0:ℂ)+(θ:ℂ)*Complex.I) = (-1:ℂ)^n := by
    rw [zero_add]
    exact exp_rectangularRotation j
  simp only [Complex.ofReal_zero,hPhase] at hShift
  have hLeft (y : ℝ) : (whittakerBarnesRootPolynomial (fun i ↦ -a i)).eval ((y:ℂ)*Complex.I)*
      whittakerBarnesIntegrand a b 0 0 θ ((y:ℂ)*Complex.I) =
      whittakerBarnesIntegrand (fun i ↦ a i+1) b 0 0 θ ((y:ℂ)*Complex.I) := by
    let z := (y:ℂ)*Complex.I
    have hz : z.re = 0 := by simp [z,Complex.mul_re]
    have hG (i : Fin (n+2)) : Complex.Gamma (((a i+1:ℝ):ℂ)+z) =
        ((a i:ℂ)+z)*Complex.Gamma ((a i:ℂ)+z) := by
      rw [Complex.ofReal_add,Complex.ofReal_one,add_right_comm]
      exact Complex.Gamma_add_one _ (fun h => (ha i).ne' (by simpa [Complex.add_re,hz] using congrArg Complex.re h))
    simp only [eval_rectangularRoot,Complex.ofReal_neg,sub_neg_eq_add,
      whittakerBarnesIntegrand,whittakerBarnesGammaProduct,pow_zero,one_mul]
    change _ = _ * ((∏ i, Complex.Gamma (((a i+1:ℝ):ℂ)+z)) * _)
    simp_rw [hG,prod_mul_distrib]
    dsimp only [z]
    simp only [add_comm]
    ring
  have hRight (y : ℝ) : (whittakerBarnesRootPolynomial b).eval ((y:ℂ)*Complex.I)*
      whittakerBarnesIntegrand a b 0 0 θ ((y:ℂ)*Complex.I) =
      (-1:ℂ)^(n+2)*whittakerBarnesIntegrand a (fun i ↦ b i+1) 0 0 θ ((y:ℂ)*Complex.I) := by
    let z := (y:ℂ)*Complex.I
    have hz : z.re = 0 := by simp [z,Complex.mul_re]
    have hG (i : Fin (n+2)) : Complex.Gamma (((b i+1:ℝ):ℂ)-z) =
        ((b i:ℂ)-z)*Complex.Gamma ((b i:ℂ)-z) := by
      rw [Complex.ofReal_add,Complex.ofReal_one,show (b i:ℂ)+1-z = ((b i:ℂ)-z)+1 by ring]
      exact Complex.Gamma_add_one _ (fun h => (hb i).ne' (by simpa [Complex.sub_re,hz] using congrArg Complex.re h))
    simp only [eval_rectangularRoot,whittakerBarnesIntegrand,whittakerBarnesGammaProduct,pow_zero,one_mul]
    change (∏ i, (z-(b i:ℂ)))*_ = (-1:ℂ)^(n+2)*(_*((∏ i, Complex.Gamma ((a i:ℂ)+z))*
      ∏ i, Complex.Gamma (((b i+1:ℝ):ℂ)-z)))
    simp_rw [hG,prod_mul_distrib]
    rw [show (∏ i, (z-(b i:ℂ))) = (-1:ℂ)^(n+2)*∏ i, ((b i:ℂ)-z) by
      simp_rw [show ∀ i, z-(b i:ℂ) = (-1:ℂ)*((b i:ℂ)-z) from fun i ↦ by ring]
      simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]]
    ring
  change (∫ y : ℝ, (whittakerBarnesRootPolynomial (fun i ↦ -a i)).eval ((y:ℂ)*Complex.I)*
    whittakerBarnesIntegrand a b 0 0 θ ((y:ℂ)*Complex.I)) = ∫ y : ℝ,
    (whittakerBarnesRootPolynomial b).eval ((y:ℂ)*Complex.I)*whittakerBarnesIntegrand a b 0 0 θ ((y:ℂ)*Complex.I)
  simp_rw [hLeft,hRight,integral_const_mul]
  unfold whittakerBarnesMomentAt at hShift
  simp only [Complex.ofReal_zero,zero_add] at hShift
  have hT : (2*(π:ℂ))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero))
  rw [mul_left_comm] at hShift
  have h := mul_left_cancel₀ hT hShift
  rw [h,← mul_assoc,← pow_add,show n+2+n = 2*(n+1) by omega,pow_mul]
  norm_num

private theorem rectangularMoment_recurrence {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (j : Fin (n+1)) :
    ∑ k ∈ range (n+2), (rectangularBarnesPolynomial a b).coeff k*
      whittakerBarnesMomentAt a b k 0 (whittakerBarnesRotation j) 0 = 0 := by
  let θ := whittakerBarnesRotation j
  let P := rectangularBarnesPolynomial a b
  let M (k : ℕ) (y : ℝ) := whittakerBarnesIntegrand a b k 0 θ ((y:ℂ)*Complex.I)
  have hθ : |θ| ≤ (n+1:ℕ)*π := (abs_whittakerBarnesRotation_le j).trans (by push_cast; linarith [pi_pos])
  have hI (k : ℕ) : Integrable (M k) := by
    simpa only [M,Complex.ofReal_zero,zero_add] using
      integrable_whittakerBarnesIntegrand a b k 0 θ 0 (by simpa using ha) (by simpa using hb) hθ
  change ∑ k ∈ range (n+2), P.coeff k*whittakerBarnesMomentAt a b k 0 θ 0 = 0
  simp only [whittakerBarnesMomentAt,Complex.ofReal_zero,zero_add,mul_left_comm _ ((2*(π:ℂ))⁻¹)]
  rw [← mul_sum]
  apply mul_eq_zero_of_right
  change (∑ k ∈ range (n+2), P.coeff k*(∫ y : ℝ, M k y)) = 0
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ ↦ (hI k).const_mul _)]
  have hEval (Q : ℂ[X]) {d : ℕ} (hD : Q.natDegree < d) (y : ℝ) :
      Q.eval ((y:ℂ)*Complex.I)*M 0 y = ∑ k ∈ range d, Q.coeff k*M k y := by
    rw [eval_eq_sum_range' hD,sum_mul]
    apply sum_congr rfl
    intro k _
    simp only [M,whittakerBarnesIntegrand,pow_zero,one_mul]
    ring
  have hInt (c : Fin (n+2) → ℝ) : Integrable (fun y : ℝ ↦
      (whittakerBarnesRootPolynomial c).eval ((y:ℂ)*Complex.I)*M 0 y) := by
    have hE := hEval (whittakerBarnesRootPolynomial c) (d := n+3) (by rw [rectangularRoot_degree]; omega)
    simp_rw [hE]
    exact integrable_finsetSum _ fun k _ ↦ (hI k).const_mul _
  have hP : P.natDegree < n+2 := (rectangularBarnesPolynomial_degree_le a b).trans_lt (Nat.lt_succ_self _)
  simp_rw [← hEval P hP]
  unfold P rectangularBarnesPolynomial
  simp only [eval_mul,eval_C,eval_sub,mul_assoc,sub_mul,integral_const_mul]
  rw [integral_sub (hInt (fun i ↦ -a i)) (hInt b)]
  rw [show (∫ y : ℝ, (whittakerBarnesRootPolynomial (fun i ↦ -a i)).eval ((y:ℂ)*Complex.I)*M 0 y) =
    ∫ y : ℝ, (whittakerBarnesRootPolynomial b).eval ((y:ℂ)*Complex.I)*M 0 y from
      integral_rectangularRoot_eq a b ha hb j,sub_self,mul_zero]

private theorem companion_mul_rectangularMomentMatrix {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i j : Fin (n+1)) :
    (whittakerBarnesCompanionMatrix (fun k : Fin (n+1) ↦ (rectangularBarnesPolynomial a b).coeff k.val)*
      (rectangularMomentMatrix a b).transpose) i j =
      whittakerBarnesMomentAt a b (i.val+1) 0 (whittakerBarnesRotation j) 0 := by
  let f (k : ℕ) := whittakerBarnesMomentAt a b k 0 (whittakerBarnesRotation j) 0
  let P := rectangularBarnesPolynomial a b
  simp only [Matrix.mul_apply,whittakerBarnesCompanionMatrix,rectangularMomentMatrix,Matrix.of_apply,
    Matrix.transpose_apply]
  by_cases hi : i = Fin.last n
  · subst i
    simp only [ite_true,Fin.val_last]
    change ∑ k : Fin (n+1), -P.coeff k.val*f k.val = f (n+1)
    simp_rw [neg_mul]
    rw [sum_neg_distrib,Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k*f k)]
    have h := rectangularMoment_recurrence a b ha hb j
    rw [sum_range_succ,rectangularBarnesPolynomial_coeff_top a b (sum_shapes_ne_zero ha hb),one_mul] at h
    change (∑ k ∈ range (n+1), P.coeff k*f k) + f (n+1) = 0 at h
    linear_combination -h
  · simp only [ite_eq_right hi]
    let k : Fin (n+1) := ⟨i.val+1,by
      have hne : i.val ≠ n := fun h ↦ hi (Fin.ext h)
      have hlt := i.isLt
      omega⟩
    rw [sum_eq_single k]
    · simp [k]
    · intro p _ hp
      have hne : p.val ≠ i.val+1 := fun he ↦ hp (Fin.ext he)
      simp [hne]
    · simp

private theorem gammaProduct_increment {d : ℕ} (c : Fin d → ℝ) (j : Fin d) (z : ℂ)
    (hz : (c j:ℂ)+z ≠ 0) :
    (∏ i, Complex.Gamma (((Function.update c j (c j+1) i:ℝ):ℂ)+z)) =
      ((c j:ℂ)+z)*∏ i, Complex.Gamma ((c i:ℂ)+z) := by
  let Q (i : Fin d) := Complex.Gamma ((c i:ℂ)+z)
  have hQ : (fun i ↦ Complex.Gamma (((Function.update c j (c j+1) i:ℝ):ℂ)+z)) =
      Function.update Q j (((c j:ℂ)+z)*Q j) := by
    funext i
    by_cases h : i=j
    · subst i
      simp only [Function.update_self,Complex.ofReal_add,Complex.ofReal_one,Q]
      rw [add_right_comm (c j:ℂ),Complex.Gamma_add_one _ hz]
    · simp [Function.update_of_ne h,Q]
  rw [hQ,prod_update_of_mem (mem_univ j),Finset.sdiff_singleton_eq_erase,mul_assoc,
    mul_prod_erase _ _ (mem_univ j)]

private theorem rectangularMoment_increment_right {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r : Fin (n+2)) (j : Fin (n+1)) (k : ℕ) :
    whittakerBarnesMomentAt a (Function.update b r (b r+1)) k 0 (whittakerBarnesRotation j) 0 =
      (b r:ℂ)*whittakerBarnesMomentAt a b k 0 (whittakerBarnesRotation j) 0 -
        whittakerBarnesMomentAt a b (k+1) 0 (whittakerBarnesRotation j) 0 := by
  let θ := whittakerBarnesRotation j
  let G (m : ℕ) (y : ℝ) := whittakerBarnesIntegrand a b m 0 θ ((y:ℂ)*Complex.I)
  have hθ : |θ| ≤ (n+1:ℕ)*π := (abs_whittakerBarnesRotation_le j).trans (by push_cast; linarith [pi_pos])
  have hI (m : ℕ) : Integrable (G m) := by
    simpa only [Complex.ofReal_zero,zero_add,G] using
      integrable_whittakerBarnesIntegrand a b m 0 θ 0 (by simpa using ha) (by simpa using hb) hθ
  simp only [whittakerBarnesMomentAt,Complex.ofReal_zero,zero_add,mul_left_comm (b r:ℂ)]
  rw [← mul_sub]
  apply congrArg ((2*(π:ℂ))⁻¹ * ·)
  rw [← integral_const_mul,← integral_sub ((hI k).const_mul _) (hI (k+1))]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  let z := (y:ℂ)*Complex.I
  have hz : (b r:ℂ)+(-z) ≠ 0 := by
    intro h
    exact (hb r).ne' (by simpa [z,Complex.add_re,Complex.mul_re] using congrArg Complex.re h)
  change whittakerBarnesIntegrand a (Function.update b r (b r+1)) k 0 θ z = (b r:ℂ)*G k y-G (k+1) y
  simp only [G,whittakerBarnesIntegrand,whittakerBarnesGammaProduct,pow_succ,sub_eq_add_neg]
  rw [gammaProduct_increment b r (-z) hz]
  dsimp only [z]
  ring

private theorem rectangularMoment_increment_left {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r : Fin (n+2)) (j : Fin (n+1)) (k : ℕ) :
    whittakerBarnesMomentAt (Function.update a r (a r+1)) b k 0 (whittakerBarnesRotation j) 0 =
      (a r:ℂ)*whittakerBarnesMomentAt a b k 0 (whittakerBarnesRotation j) 0 +
        whittakerBarnesMomentAt a b (k+1) 0 (whittakerBarnesRotation j) 0 := by
  let θ := whittakerBarnesRotation j
  let G (m : ℕ) (y : ℝ) := whittakerBarnesIntegrand a b m 0 θ ((y:ℂ)*Complex.I)
  have hθ : |θ| ≤ (n+1:ℕ)*π := (abs_whittakerBarnesRotation_le j).trans (by push_cast; linarith [pi_pos])
  have hI (m : ℕ) : Integrable (G m) := by
    simpa only [Complex.ofReal_zero,zero_add,G] using
      integrable_whittakerBarnesIntegrand a b m 0 θ 0 (by simpa using ha) (by simpa using hb) hθ
  simp only [whittakerBarnesMomentAt,Complex.ofReal_zero,zero_add,mul_left_comm (a r:ℂ)]
  rw [← mul_add]
  apply congrArg ((2*(π:ℂ))⁻¹ * ·)
  rw [← integral_const_mul,← integral_add ((hI k).const_mul _) (hI (k+1))]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  let z := (y:ℂ)*Complex.I
  have hz : (a r:ℂ)+z ≠ 0 := by
    intro h
    exact (ha r).ne' (by simpa [z,Complex.add_re,Complex.mul_re] using congrArg Complex.re h)
  change whittakerBarnesIntegrand (Function.update a r (a r+1)) b k 0 θ z = (a r:ℂ)*G k y+G (k+1) y
  simp only [G,whittakerBarnesIntegrand,whittakerBarnesGammaProduct,pow_succ]
  rw [gammaProduct_increment a r z hz]
  dsimp only [z]
  ring

private theorem det_rectangularCompanion_sub {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (z : ℂ) :
    (Matrix.diagonal (fun _ : Fin (n+1) ↦ z)-whittakerBarnesCompanionMatrix
      (fun j : Fin (n+1) ↦ (rectangularBarnesPolynomial a b).coeff j.val)).det =
      (rectangularBarnesPolynomial a b).eval z := by
  rw [det_diagonal_sub_whittakerBarnesCompanionMatrix,
    eval_eq_sum_range' ((rectangularBarnesPolynomial_degree_le a b).trans_lt (Nat.lt_succ_self _)),
    sum_range_succ,rectangularBarnesPolynomial_coeff_top a b (sum_shapes_ne_zero ha hb),one_mul,
    Fin.sum_univ_eq_sum_range (fun j ↦ (rectangularBarnesPolynomial a b).coeff j*z^j),add_comm]

/-- Incrementing one right-hand shape in the rectangular Barnes integral
multiplies it by its Euler Gamma-product ratio. -/
theorem whittakerRectangularBarnesIntegral_increment_right {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (j : Fin (n+2)) :
    whittakerRectangularBarnesIntegral a (Function.update b j (b j+1)) =
      ((∏ i, ((a i:ℂ)+(b j:ℂ))) / ((∑ i, (a i:ℂ)) + ∑ i, (b i:ℂ))) *
        whittakerRectangularBarnesIntegral a b := by
  let M := rectangularMomentMatrix a b
  let B := Function.update b j (b j+1)
  let C := whittakerBarnesCompanionMatrix (fun k : Fin (n+1) ↦ (rectangularBarnesPolynomial a b).coeff k.val)
  have hB (i : Fin (n+2)) : 0 < B i := by
    by_cases h : i=j
    · subst i
      simpa only [B,Function.update_self] using add_pos (hb j) one_pos
    · simpa only [B,Function.update_of_ne h] using hb i
  have hM : (rectangularMomentMatrix a B).transpose = (Matrix.diagonal (fun _ ↦ (b j:ℂ))-C)*M.transpose := by
    ext i k
    rw [sub_mul,Matrix.sub_apply,Matrix.diagonal_mul,companion_mul_rectangularMomentMatrix a b ha hb]
    exact rectangularMoment_increment_right a b ha hb j k i.val
  rw [rectangularMomentMatrix_eq a B ha hB,rectangularMomentMatrix_eq a b ha hb,
    ← Matrix.det_transpose (rectangularMomentMatrix a B),hM,Matrix.det_mul,det_rectangularCompanion_sub a b ha hb,
    eval_rectangularBarnesPolynomial_right,Matrix.det_transpose]
  ring

/-- Incrementing one left-hand shape in the rectangular Barnes integral
multiplies it by the corresponding Euler Gamma-product ratio. -/
theorem whittakerRectangularBarnesIntegral_increment_left {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (j : Fin (n+2)) :
    whittakerRectangularBarnesIntegral (Function.update a j (a j+1)) b =
      ((∏ i, ((a j:ℂ)+(b i:ℂ))) / ((∑ i, (a i:ℂ)) + ∑ i, (b i:ℂ))) *
        whittakerRectangularBarnesIntegral a b := by
  let M := rectangularMomentMatrix a b
  let A := Function.update a j (a j+1)
  let C := whittakerBarnesCompanionMatrix (fun k : Fin (n+1) ↦ (rectangularBarnesPolynomial a b).coeff k.val)
  have hA (i : Fin (n+2)) : 0 < A i := by
    by_cases h : i=j
    · subst i
      simpa only [A,Function.update_self] using add_pos (ha j) one_pos
    · simpa only [A,Function.update_of_ne h] using ha i
  have hM : (rectangularMomentMatrix A b).transpose = (Matrix.diagonal (fun _ ↦ (a j:ℂ))+C)*M.transpose := by
    ext i k
    rw [add_mul,Matrix.add_apply,Matrix.diagonal_mul,companion_mul_rectangularMomentMatrix a b ha hb]
    exact rectangularMoment_increment_left a b ha hb j k i.val
  have hN : Matrix.diagonal (fun _ : Fin (n+1) ↦ (a j:ℂ))+C =
      -(Matrix.diagonal (fun _ : Fin (n+1) ↦ -(a j:ℂ))-C) := by
    rw [neg_sub,← Matrix.diagonal_neg]
    abel
  have hSign : (-1:ℂ)^(n+1)*(-1:ℂ)^(n+1) = 1 := by
    rw [← pow_add,show (n+1)+(n+1) = 2*(n+1) by omega,pow_mul]
    norm_num
  rw [rectangularMomentMatrix_eq A b hA hb,rectangularMomentMatrix_eq a b ha hb,
    ← Matrix.det_transpose (rectangularMomentMatrix A b),hM,hN,Matrix.det_mul,Matrix.det_neg,
    det_rectangularCompanion_sub a b ha hb,eval_rectangularBarnesPolynomial_left,Matrix.det_transpose,
    Fintype.card_fin,← mul_assoc,hSign,one_mul]
  ring

end HalfSpaceKPZ.Polymer
