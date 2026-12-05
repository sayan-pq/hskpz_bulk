module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesShift
public import HalfSpaceKPZ.Polymer.WhittakerBarnesWronskian
public import HalfSpaceKPZ.Polymer.WhittakerBarnesSpectralDet
public import HalfSpaceKPZ.Polymer.WhittakerBarnesCompanionDet
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The logarithmic Barnes differential system and its determinant -/

public section

open Finset Filter Matrix MeasureTheory Polynomial Real
open scoped Topology Polynomial

namespace HalfSpaceKPZ.Polymer

/-- Roots of one sign of the scalar Barnes differential equation. -/
@[expose] noncomputable def whittakerBarnesRootPolynomial {d : ℕ} (c : Fin d → ℝ) : ℂ[X] :=
  ∏ i, (X - C (c i:ℂ))

private theorem whittakerBarnesRootPolynomial_degree {d : ℕ} (c : Fin d → ℝ) :
    (whittakerBarnesRootPolynomial c).natDegree = d := by
  rw [whittakerBarnesRootPolynomial,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

private theorem whittakerBarnesRootPolynomial_coeff_top {d : ℕ} (c : Fin d → ℝ) :
    (whittakerBarnesRootPolynomial c).coeff d = 1 := by
  have h : (whittakerBarnesRootPolynomial c).Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  simpa only [whittakerBarnesRootPolynomial_degree] using h.coeff_natDegree

private theorem whittakerBarnesRootPolynomial_coeff_pred {n : ℕ} (c : Fin (n+1) → ℝ) :
    (whittakerBarnesRootPolynomial c).coeff n = -∑ i, (c i:ℂ) := by
  simpa only [whittakerBarnesRootPolynomial,Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel] using
    prod_X_sub_C_coeff_card_pred (univ : Finset (Fin (n+1))) (fun i ↦ (c i:ℂ)) (by simp)

private theorem exp_whittakerBarnesRotation {n : ℕ} (j : Fin (n+1)) :
    Complex.exp ((whittakerBarnesRotation j:ℂ)*Complex.I) = (-1:ℂ)^n := by
  unfold whittakerBarnesRotation
  push_cast
  rw [show (π:ℂ)*(↑n-2*↑j.val)*Complex.I = (n:ℂ)*((π:ℂ)*Complex.I)-
    (j.val:ℂ)*(2*(π:ℂ)*Complex.I) by ring,Complex.exp_sub,Complex.exp_natCast_mul,
    Complex.exp_natCast_mul,Complex.exp_pi_mul_I,Complex.exp_two_pi_mul_I,one_pow,div_one]

private theorem eval_whittakerBarnesRootPolynomial {d : ℕ} (c : Fin d → ℝ) (z : ℂ) :
    (whittakerBarnesRootPolynomial c).eval z = ∏ i, (z-(c i:ℂ)) := by simp [whittakerBarnesRootPolynomial,eval_prod]

private theorem coeff_sum_whittakerBarnesMoment {n : ℕ} (a b c : Fin (n+1) → ℝ) (t θ : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hθ : |θ| ≤ n*π) :
    (∑ k ∈ range (n+2), (whittakerBarnesRootPolynomial c).coeff k*whittakerBarnesMomentAt a b k t θ 0) =
      (2*(π:ℂ))⁻¹ * ∫ y : ℝ, (whittakerBarnesRootPolynomial c).eval ((y:ℂ)*Complex.I)*
        whittakerBarnesIntegrand a b 0 t θ ((y:ℂ)*Complex.I) := by
  have hI (k : ℕ) : Integrable (fun y : ℝ ↦ whittakerBarnesIntegrand a b k t θ ((y:ℂ)*Complex.I)) := by
    simpa only [Complex.ofReal_zero,zero_add,add_zero,sub_zero] using
      integrable_whittakerBarnesIntegrand a b k t θ 0 (by simpa using ha) (by simpa using hb) hθ
  simp only [whittakerBarnesMomentAt,Complex.ofReal_zero,zero_add,
    mul_left_comm _ ((2*(π:ℂ))⁻¹)]
  rw [← mul_sum]
  apply congrArg ((2*(π:ℂ))⁻¹ * ·)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ ↦ (hI k).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  have hd : (whittakerBarnesRootPolynomial c).natDegree < n+2 := by
    rw [whittakerBarnesRootPolynomial_degree]; omega
  dsimp only
  rw [eval_eq_sum_range' hd,Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  unfold whittakerBarnesIntegrand
  rw [pow_zero,one_mul]
  ring

private theorem whittakerBarnesRecurrence {n : ℕ} (a b : Fin (n+1) → ℝ) (t : ℝ) (j : Fin (n+1))
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∑ k ∈ range (n+2), ((whittakerBarnesRootPolynomial b).coeff k+
      (exp t:ℂ)*(whittakerBarnesRootPolynomial (fun i ↦ -a i)).coeff k)*
      whittakerBarnesMomentAt a b k t (whittakerBarnesRotation j) 0 = 0 := by
  let θ := whittakerBarnesRotation j
  let F (c : Fin (n+1) → ℝ) := ∑ k ∈ range (n+2),
    (whittakerBarnesRootPolynomial c).coeff k*whittakerBarnesMomentAt a b k t θ 0
  have hθ := abs_whittakerBarnesRotation_le j
  have hG (c : ℝ) (hc : 0 < c) (ε : ℂ) (hε : ε.re = 0) (z : ℂ)
      (hz : z = (c:ℂ)+ε) : Complex.Gamma (z+1) = z*Complex.Gamma z := by
    apply Complex.Gamma_add_one z
    intro h
    have he := congrArg Complex.re h
    rw [hz,Complex.add_re,Complex.ofReal_re,hε,add_zero,Complex.zero_re] at he
    exact hc.ne' he
  have hLeft : F b = (-1:ℂ)^(n+1)*whittakerBarnesMomentAt a (fun i ↦ b i+1) 0 t θ 0 := by
    dsimp only [F]
    rw [coeff_sum_whittakerBarnesMoment a b b t θ ha hb hθ]
    unfold whittakerBarnesMomentAt
    rw [mul_left_comm ((-1:ℂ)^(n+1))]
    apply congrArg ((2*(π:ℂ))⁻¹ * ·)
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y ↦ ?_
    let z := (y:ℂ)*Complex.I
    have hz : z.re = 0 := by simp [z,Complex.mul_re]
    have hGamma (i : Fin (n+1)) : Complex.Gamma (((b i+1:ℝ):ℂ)-z) =
        ((b i:ℂ)-z)*Complex.Gamma ((b i:ℂ)-z) := by
      rw [Complex.ofReal_add,Complex.ofReal_one,show (b i:ℂ)+1-z = ((b i:ℂ)-z)+1 by ring]
      exact hG (b i) (hb i) (-z) (by simp [hz]) _ (by ring)
    simp only [Complex.ofReal_zero,zero_add,eval_whittakerBarnesRootPolynomial,
      whittakerBarnesIntegrand,whittakerBarnesGammaProduct,pow_zero,one_mul]
    change (∏ i, (z-(b i:ℂ)))*(_*((∏ i, Complex.Gamma ((a i:ℂ)+z))*
      ∏ i, Complex.Gamma ((b i:ℂ)-z))) = (-1:ℂ)^(n+1)*(_*((∏ i, Complex.Gamma ((a i:ℂ)+z))*
      ∏ i, Complex.Gamma (((b i+1:ℝ):ℂ)-z)))
    simp_rw [hGamma,prod_mul_distrib]
    rw [show (∏ i, (z-(b i:ℂ))) = (-1:ℂ)^(n+1)*∏ i, ((b i:ℂ)-z) by
      simp_rw [show ∀ i, z-(b i:ℂ) = (-1:ℂ)*((b i:ℂ)-z) from fun i ↦ by ring]
      simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]]
    ring
  have hRight : F (fun i ↦ -a i) = whittakerBarnesMomentAt (fun i ↦ a i+1) b 0 t θ 0 := by
    dsimp only [F]
    rw [coeff_sum_whittakerBarnesMoment _ _ _ t θ ha hb hθ]
    unfold whittakerBarnesMomentAt
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun y ↦ ?_
    let z := (y:ℂ)*Complex.I
    have hz : z.re = 0 := by simp [z,Complex.mul_re]
    have hGamma (i : Fin (n+1)) : Complex.Gamma (((a i+1:ℝ):ℂ)+z) =
        ((a i:ℂ)+z)*Complex.Gamma ((a i:ℂ)+z) := by
      rw [Complex.ofReal_add,Complex.ofReal_one,show (a i:ℂ)+1+z = ((a i:ℂ)+z)+1 by ring]
      exact hG (a i) (ha i) z hz _ rfl
    simp only [Complex.ofReal_zero,zero_add,eval_whittakerBarnesRootPolynomial,Complex.ofReal_neg,sub_neg_eq_add,
      whittakerBarnesIntegrand,whittakerBarnesGammaProduct,pow_zero,one_mul]
    change (∏ i, (z+(a i:ℂ)))*(_*((∏ i, Complex.Gamma ((a i:ℂ)+z))*
      ∏ i, Complex.Gamma ((b i:ℂ)-z))) = _*((∏ i, Complex.Gamma (((a i+1:ℝ):ℂ)+z))*
      ∏ i, Complex.Gamma ((b i:ℂ)-z))
    simp_rw [hGamma,prod_mul_distrib,add_comm z]
    ring
  have hPhase : (-1:ℂ)^(n+1)*Complex.exp ((t:ℂ)+(θ:ℂ)*Complex.I) = -(exp t:ℂ) := by
    rw [Complex.exp_add,exp_whittakerBarnesRotation j,← Complex.ofReal_exp,pow_succ]
    have h := (show ((-1:ℂ)^n)^2 = 1 by rw [← pow_mul,mul_comm,pow_mul]; norm_num)
    linear_combination -(exp t:ℂ)*h
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  change F b + (exp t:ℂ)*F (fun i ↦ -a i) = 0
  rw [hLeft,hRight,whittakerBarnesMomentAt_add_one_eq a b t θ ha hb hθ,← mul_assoc,hPhase,neg_mul,neg_add_cancel]

/-- The logarithm of the explicit scalar factor in Abel's determinant identity. -/
@[expose] noncomputable def whittakerBarnesAbelExponent {d : ℕ} (a b : Fin d → ℝ) (t : ℝ) : ℝ :=
  (∑ i, b i)*t-((∑ i, a i)+∑ i, b i)*log (1+exp t)

private noncomputable def whittakerBarnesCompanion {n : ℕ} (a b : Fin (n+1) → ℝ) (t : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun k p ↦ if k = Fin.last n then
    -((whittakerBarnesRootPolynomial b).coeff p.val +
      (exp t:ℂ)*(whittakerBarnesRootPolynomial (fun i ↦ -a i)).coeff p.val)/(1+(exp t:ℂ))
    else if p.val = k.val+1 then 1 else 0

private theorem whittakerBarnesCompanion_trace {n : ℕ} (a b : Fin (n+1) → ℝ) (t : ℝ) :
    ∑ i, whittakerBarnesCompanion a b t i i =
      (∑ i, (b i:ℂ))-((∑ i, (a i:ℂ))+∑ i, (b i:ℂ)) * ((exp t:ℂ)/(1+(exp t:ℂ))) := by
  let A := whittakerBarnesCompanion a b t
  change ∑ i, A i i = _
  rw [sum_eq_single (Fin.last n)]
  · simp only [A,whittakerBarnesCompanion,Matrix.of_apply,ite_true,Fin.val_last,
      whittakerBarnesRootPolynomial_coeff_pred,Complex.ofReal_neg,sum_neg_distrib,neg_neg]
    have h : (1:ℂ)+(exp t:ℂ) ≠ 0 := by
      exact_mod_cast (show (1:ℝ)+exp t ≠ 0 by positivity)
    field_simp
    ring
  · intro i _ hi
    simp only [A,whittakerBarnesCompanion,Matrix.of_apply,ite_eq_right hi,ite_eq_right (show i.val ≠ i.val+1 by omega)]
  · simp

private theorem hasDerivAt_whittakerBarnesMomentMatrix_transpose {n : ℕ}
    (a b : Fin (n+1) → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (t : ℝ) (i j : Fin (n+1)) :
    HasDerivAt (fun s ↦ (whittakerBarnesMomentMatrix a b s).transpose i j)
      (((whittakerBarnesCompanion a b t)*(whittakerBarnesMomentMatrix a b t).transpose) i j) t := by
  let f (k : ℕ) := whittakerBarnesMomentAt a b k t (whittakerBarnesRotation j) 0
  have hD := hasDerivAt_whittakerBarnesMomentAt_zero a b i.val t (whittakerBarnesRotation j) ha hb
    (abs_whittakerBarnesRotation_le j)
  change HasDerivAt (fun s ↦ whittakerBarnesMomentAt a b i.val s (whittakerBarnesRotation j) 0) _ t
  suffices f (i.val+1) = ((whittakerBarnesCompanion a b t)*(whittakerBarnesMomentMatrix a b t).transpose) i j by
    rw [← this]
    exact hD
  simp only [Matrix.mul_apply,whittakerBarnesCompanion,whittakerBarnesMomentMatrix,Matrix.of_apply,
    Matrix.transpose_apply]
  by_cases hi : i = Fin.last n
  · subst i
    simp only [ite_true,Fin.val_last]
    change f (n+1) = ∑ k : Fin (n+1),
      (-((whittakerBarnesRootPolynomial b).coeff k.val+
        (exp t:ℂ)*(whittakerBarnesRootPolynomial (fun i ↦ -a i)).coeff k.val)/(1+(exp t:ℂ)))*f k.val
    simp_rw [div_mul_eq_mul_div,neg_mul]
    rw [← sum_div,sum_neg_distrib,Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ((whittakerBarnesRootPolynomial b).coeff k+(exp t:ℂ)*
        (whittakerBarnesRootPolynomial (fun i ↦ -a i)).coeff k)*f k)]
    have h := whittakerBarnesRecurrence a b t j ha hb
    rw [sum_range_succ] at h
    simp only [whittakerBarnesRootPolynomial_coeff_top,mul_one] at h
    have hDen : (1:ℂ)+(exp t:ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ)+exp t ≠ 0 by positivity)
    apply (eq_div_iff hDen).mpr
    linear_combination h
  · simp only [ite_eq_right hi]
    let k : Fin (n+1) := ⟨i.val+1,by
      have hne : i.val ≠ n := fun h ↦ hi (Fin.ext h)
      have hlt := i.isLt
      omega⟩
    rw [sum_eq_single k]
    · simp [k,f]
    · intro p _ hp
      have hne : p.val ≠ i.val+1 := fun he ↦ hp (Fin.ext he)
      simp [hne]
    · simp

/-- Abel's identity fixes the dependence of the Barnes determinant on the
positive argument. Only the constant determined by the first residues remains. -/
theorem exists_det_whittakerBarnesMomentMatrix_eq {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ c : ℂ, ∀ t : ℝ, (whittakerBarnesMomentMatrix a b t).det =
      c*Complex.exp (whittakerBarnesAbelExponent a b t:ℂ) := by
  have hφ (t : ℝ) : HasDerivAt (fun s ↦ (whittakerBarnesAbelExponent a b s:ℂ))
      (∑ i, whittakerBarnesCompanion a b t i i) t := by
    have hLog := (Real.hasDerivAt_log (show (1:ℝ)+exp t ≠ 0 by positivity)).comp t
      ((Real.hasDerivAt_exp t).const_add 1)
    have hd := (((hasDerivAt_id t).const_mul (∑ i, b i)).sub
      (hLog.const_mul ((∑ i, a i)+∑ i, b i))).ofReal_comp
    rw [whittakerBarnesCompanion_trace]
    convert hd using 1
    · rfl
    · push_cast
      simp only [mul_one,div_eq_mul_inv]
      ring
  simpa only [Matrix.det_transpose] using (exists_det_eq_exp_of_mulSystem
    (hasDerivAt_whittakerBarnesMomentMatrix_transpose a b ha hb) hφ)

private theorem whittakerBarnesMomentAt_update_right {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : Fin (n+1)) (k : ℕ)
    (t θ : ℝ) (hθ : |θ| ≤ n*π) :
    whittakerBarnesMomentAt a (Function.update b i (b i+1)) k t θ 0 =
      (b i:ℂ)*whittakerBarnesMomentAt a b k t θ 0 - whittakerBarnesMomentAt a b (k+1) t θ 0 := by
  let G (m : ℕ) (y : ℝ) := whittakerBarnesIntegrand a b m t θ ((y:ℂ)*Complex.I)
  have hI (m : ℕ) : Integrable (G m) := by
    simpa only [Complex.ofReal_zero,zero_add,G] using
      integrable_whittakerBarnesIntegrand a b m t θ 0 (by simpa using ha) (by simpa using hb) hθ
  simp only [whittakerBarnesMomentAt,Complex.ofReal_zero,zero_add,mul_left_comm (b i:ℂ)]
  rw [← mul_sub]
  apply congrArg ((2*(π:ℂ))⁻¹ * ·)
  rw [← integral_const_mul,← integral_sub ((hI k).const_mul _) (hI (k+1))]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  let z := (y:ℂ)*Complex.I
  let Q (j : Fin (n+1)) := Complex.Gamma ((b j:ℂ)-z)
  have hz : ((b i:ℂ)-z) ≠ 0 := by
    intro h
    exact (hb i).ne' (by simpa [z,Complex.sub_re,Complex.mul_re] using congrArg Complex.re h)
  have hQ : (fun j ↦ Complex.Gamma (((Function.update b i (b i+1) j:ℝ):ℂ)-z)) =
      Function.update Q i (((b i:ℂ)-z)*Q i) := by
    funext j
    by_cases h : j=i
    · subst j
      simp only [Function.update_self,Complex.ofReal_add,Complex.ofReal_one,Q]
      rw [show (b i:ℂ)+1-z = (b i:ℂ)-z+1 by ring,Complex.Gamma_add_one _ hz]
    · simp [Function.update_of_ne h,Q]
  have hProd : (∏ j, (Function.update Q i (((b i:ℂ)-z)*Q i)) j) =
      ((b i:ℂ)-z)*∏ j, Q j := by
    rw [prod_update_of_mem (mem_univ i),Finset.sdiff_singleton_eq_erase,mul_assoc,
      mul_prod_erase _ _ (mem_univ i)]
  change whittakerBarnesIntegrand a (Function.update b i (b i+1)) k t θ z = (b i:ℂ)*G k y-G (k+1) y
  simp only [G,whittakerBarnesIntegrand,whittakerBarnesGammaProduct,pow_succ]
  rw [show (∏ j, Complex.Gamma (((Function.update b i (b i+1) j:ℝ):ℂ)-z)) =
      ((b i:ℂ)-z)*∏ j, Q j by rw [hQ,hProd]]
  dsimp only [Q,z]
  ring

private theorem det_diagonal_sub_whittakerBarnesCompanion {n : ℕ} (a b : Fin (n+1) → ℝ)
    (t : ℝ) (i : Fin (n+1)) :
    (Matrix.diagonal (fun _ : Fin (n+1) ↦ (b i:ℂ))-whittakerBarnesCompanion a b t).det =
      ((exp t:ℂ)/(1+(exp t:ℂ)))*∏ j, ((b i:ℂ)+(a j:ℂ)) := by
  let p := whittakerBarnesRootPolynomial b
  let q := whittakerBarnesRootPolynomial (fun j ↦ -a j)
  let z := (b i:ℂ)
  let e := (exp t:ℂ)
  let c (j : Fin (n+1)) := (p.coeff j.val+e*q.coeff j.val)/(1+e)
  have hA : whittakerBarnesCompanion a b t = whittakerBarnesCompanionMatrix c := by
    ext j k
    simp only [whittakerBarnesCompanion,whittakerBarnesCompanionMatrix,Matrix.of_apply,c,p,q,e,neg_div]
  have hP (f : Fin (n+1) → ℝ) : (whittakerBarnesRootPolynomial f).eval z =
      (∑ j : Fin (n+1), (whittakerBarnesRootPolynomial f).coeff j.val*z^j.val)+z^(n+1) := by
    have hDeg : (whittakerBarnesRootPolynomial f).natDegree < n+2 := by
      rw [whittakerBarnesRootPolynomial_degree]; omega
    rw [eval_eq_sum_range' hDeg,Finset.sum_range_succ,whittakerBarnesRootPolynomial_coeff_top,
      one_mul,Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (whittakerBarnesRootPolynomial f).coeff j*z^j)]
  have hDen : 1+e ≠ 0 := by
    dsimp only [e]
    exact_mod_cast (show (1:ℝ)+exp t ≠ 0 by positivity)
  have hVal : z^(n+1)+∑ j, c j*z^j.val = (p.eval z+e*q.eval z)/(1+e) := by
    dsimp only [c,p,q]
    simp_rw [div_mul_eq_mul_div,← Finset.sum_div,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    rw [hP,hP]
    field_simp
    ring
  have hp : p.eval z = 0 := by
    dsimp only [p]
    rw [eval_whittakerBarnesRootPolynomial]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have hq : q.eval z = ∏ j, (z+(a j:ℂ)) := by simp only [q,eval_whittakerBarnesRootPolynomial,Complex.ofReal_neg,sub_neg_eq_add]
  rw [hA,det_diagonal_sub_whittakerBarnesCompanionMatrix,hVal,hp,hq,zero_add]
  dsimp only [z,e]
  ring

/-- Increasing one right shape by one multiplies the entire Barnes
determinant by the exact Gamma and Abel ratio. -/
theorem det_whittakerBarnesMomentMatrix_update_right {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : Fin (n+1)) (t : ℝ) :
    (whittakerBarnesMomentMatrix a (Function.update b i (b i+1)) t).det =
      (whittakerBarnesMomentMatrix a b t).det*
        (((exp t:ℂ)/(1+(exp t:ℂ)))*∏ j, ((b i:ℂ)+(a j:ℂ))) := by
  let M := whittakerBarnesMomentMatrix a b t
  let A := whittakerBarnesCompanion a b t
  let D := Matrix.diagonal (fun _ : Fin (n+1) ↦ (b i:ℂ))
  have hM : whittakerBarnesMomentMatrix a (Function.update b i (b i+1)) t = M*(D-A.transpose) := by
    ext j k
    simp only [whittakerBarnesMomentMatrix,Matrix.of_apply]
    rw [whittakerBarnesMomentAt_update_right a b ha hb i k.val t (whittakerBarnesRotation j)
      (abs_whittakerBarnesRotation_le j),Matrix.mul_sub,Matrix.sub_apply]
    have h₁ : (M*D) j k = (b i:ℂ)*M j k := by
      dsimp only [D]
      rw [Matrix.mul_diagonal,mul_comm]
    have h₀ := hasDerivAt_whittakerBarnesMomentAt_zero a b k.val t (whittakerBarnesRotation j) ha hb
      (abs_whittakerBarnesRotation_le j)
    have hD := hasDerivAt_whittakerBarnesMomentMatrix_transpose a b ha hb t k j
    have h₂ : whittakerBarnesMomentAt a b (k.val+1) t (whittakerBarnesRotation j) 0 = (M*A.transpose) j k := by
      rw [← Matrix.transpose_apply (M*A.transpose) k j,Matrix.transpose_mul,Matrix.transpose_transpose]
      exact h₀.unique hD
    rw [h₁,h₂]
    rfl
  have hD : (D-A.transpose).det = (D-A).det := by
    rw [← Matrix.det_transpose (D-A.transpose),Matrix.transpose_sub,Matrix.transpose_transpose]
    simp only [D,Matrix.diagonal_transpose]
  rw [hM,Matrix.det_mul,hD,det_diagonal_sub_whittakerBarnesCompanion a b t i]

end HalfSpaceKPZ.Polymer
