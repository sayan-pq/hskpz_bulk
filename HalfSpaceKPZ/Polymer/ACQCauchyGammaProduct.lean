module

public import HalfSpaceKPZ.Polymer.ACQFixedNodeAndreief
public import HalfSpaceKPZ.Polymer.CauchyPairProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # Cancelling the Cauchy denominators in the finite Gamma integral -/

public section

open Finset Matrix Real

namespace HalfSpaceKPZ.Polymer

/-- Product of the reflection factors over the increasing pairs of nodes. -/
@[expose] noncomputable def gammaSinePairProduct {d : ℕ} (x : Fin d → ℂ) : ℂ :=
  ∏ p ∈ spectrumPairs d, (x p.2-x p.1)*Complex.sin ((π:ℂ)*(x p.2-x p.1))

/-- The number of ordered off-diagonal pairs is twice the number of
increasing pairs. -/
theorem two_mul_card_spectrumPairs (d : ℕ) : 2*(spectrumPairs d).card = d*(d-1) := by
  let f (p : Fin d × Fin d) : ℕ := if p.1 = p.2 then 0 else 1
  have hf (i : Fin d) : f (i,i) = 0 := by simp [f]
  have he := sum_all_pairs_eq_sum_spectrumPairs f hf
  rw [Fintype.sum_prod_type] at he
  have hRow (i : Fin d) : (∑ j, f (i,j)) = d-1 := by
    rw [← sum_erase_add _ _ (mem_univ i),hf,add_zero]
    have hEq (j : Fin d) (hj : j ∈ univ.erase i) : f (i,j) = 1 := by
      simp [f,(mem_erase.mp hj).1.symm]
    rw [sum_congr rfl hEq]
    simp [card_erase_of_mem]
  simp_rw [hRow] at he
  have hPair : (∑ p ∈ spectrumPairs d, (f p+f p.swap)) = 2*(spectrumPairs d).card := by
    have hP (p : Fin d × Fin d) (hp : p ∈ spectrumPairs d) : f p+f p.swap = 2 := by
      have h : p.1 < p.2 := by simpa [spectrumPairs] using hp
      simp [f,Prod.swap,h.ne,h.ne.symm]
    rw [sum_congr rfl hP]
    simp [Nat.mul_comm]
  rw [hPair,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he.symm

private theorem sine_inverse_kernel {n : ℕ} (x y : Fin (n+1) → ℂ) :
    (Matrix.of fun i j ↦ (π:ℂ)/Complex.sin ((π:ℂ)*(y i-x j))).det =
      (-(π:ℂ))^(n+1) *
        (Matrix.of fun i j ↦ (Complex.sin ((π:ℂ)*(x i-y j)))⁻¹).det := by
  rw [← Matrix.det_transpose]
  have h : (Matrix.of fun i j ↦ (π:ℂ)/Complex.sin ((π:ℂ)*(y i-x j))).transpose =
      Matrix.of (fun i j ↦ (-(π:ℂ))*(Complex.sin ((π:ℂ)*(x i-y j)))⁻¹) := by
    ext i j
    simp only [Matrix.transpose_apply,Matrix.of_apply]
    rw [← neg_sub (x i) (y j),mul_neg,Complex.sin_neg,div_neg,div_eq_mul_inv,neg_mul]
  rw [h]
  have hM := Matrix.det_mul_column (fun _ : Fin (n+1) ↦ -(π:ℂ))
    (Matrix.of fun i j ↦ (Complex.sin ((π:ℂ)*(x i-y j)))⁻¹)
  simpa only [Matrix.of_apply,prod_const,card_univ,Fintype.card_fin] using hM

/-- The product of the two finite Cauchy determinants exposes exactly one
rational-and-sine factor for each pair of contour variables. -/
theorem det_cauchy_mul_sine_eq_pairProduct {n : ℕ} (x y : Fin (n+1) → ℂ)
    (hy : Function.Injective (fun j ↦ Complex.exp (2*(π:ℂ)*y j*Complex.I)))
    (hxy : ∀ i j, Complex.exp (2*(π:ℂ)*x i*Complex.I) ≠ Complex.exp (2*(π:ℂ)*y j*Complex.I)) :
    (Matrix.of fun i j ↦ (x j-y i)⁻¹).det *
      (Matrix.of fun i j ↦ (π:ℂ)/Complex.sin ((π:ℂ)*(y i-x j))).det =
      (-(π:ℂ))^(n+1)*gammaSinePairProduct x*gammaSinePairProduct y /
        (∏ i, ∏ j, (x i-y j)*Complex.sin ((π:ℂ)*(x i-y j))) := by
  have hy' : Function.Injective y := fun _ _ h ↦ hy (congrArg (fun z : ℂ ↦ Complex.exp (2*(π:ℂ)*z*Complex.I)) h)
  have hxy' (i j) : x i ≠ y j := fun h ↦ hxy i j (congrArg (fun z : ℂ ↦ Complex.exp (2*(π:ℂ)*z*Complex.I)) h)
  have hC : (Matrix.of fun i j ↦ (x j-y i)⁻¹).det =
      (Matrix.of fun i j ↦ (x i-y j)⁻¹).det := by
    rw [← Matrix.det_transpose]
    rfl
  have hyPair (p : Fin (n+1) × Fin (n+1)) :
      (y p.1-y p.2)*Complex.sin ((π:ℂ)*(y p.1-y p.2)) =
      (y p.2-y p.1)*Complex.sin ((π:ℂ)*(y p.2-y p.1)) := by
    rw [← neg_sub (y p.2) (y p.1),mul_neg,Complex.sin_neg,neg_mul_neg]
  rw [hC,sine_inverse_kernel,det_cauchy_eq_pairProduct x y hy' hxy',
    det_sin_cauchy_eq_pairProduct x y hy hxy]
  unfold gammaSinePairProduct
  simp_rw [prod_mul_distrib]
  have hyP : (∏ p ∈ spectrumPairs (n+1), (y p.1-y p.2)*Complex.sin ((π:ℂ)*(y p.1-y p.2))) =
      ∏ p ∈ spectrumPairs (n+1), (y p.2-y p.1)*Complex.sin ((π:ℂ)*(y p.2-y p.1)) := by
    simp_rw [hyPair]
  simp only [prod_mul_distrib] at hyP
  rw [← hyP]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem exp_two_pi_mul_I_inj_of_strip {z w : ℂ}
    (hl : -1 < (z-w).re) (hu : (z-w).re < 1)
    (h : Complex.exp (2*(π:ℂ)*z*Complex.I) = Complex.exp (2*(π:ℂ)*w*Complex.I)) : z = w := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  let P := (2:ℂ)*(π:ℂ)*Complex.I
  have hP : P ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
  have hz : P*(z-w) = P*(k:ℂ) := by
    unfold P
    linear_combination hk
  have hz' := mul_left_cancel₀ hP hz
  have hre : (z-w).re = (k:ℝ) := by simp [hz']
  have hkl : (-1:ℤ) < k := by exact_mod_cast (show -1 < (k:ℝ) by simpa only [hre] using hl)
  have hku : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by simpa only [hre] using hu)
  have hk0 : k = 0 := by omega
  exact sub_eq_zero.mp (by simpa only [hk0,Int.cast_zero] using hz')

private theorem Gamma_inv_div_sine_mul_of_left_strip {z : ℂ} (hlo : -1 < z.re) (hhi : z.re < 0) :
    (Complex.Gamma z)⁻¹/(z*Complex.sin ((π:ℂ)*z)) = Complex.Gamma (-z)/(-(π:ℂ)) := by
  have h0 : z ≠ 0 := by intro h; rw [h,Complex.zero_re] at hhi; exact (lt_irrefl _ hhi)
  have hSin := complex_sin_pi_mul_ne_zero_of_strip hlo (hhi.trans one_pos) h0
  rw [Gamma_inv_eq_reflection_in_strip hlo (hhi.trans one_pos),
    show 1-z = -z+1 by ring,Complex.Gamma_add_one _ (neg_ne_zero.mpr h0)]
  field_simp [h0,hSin,Complex.ofReal_ne_zero.mpr pi_ne_zero]
  rw [mul_comm z (π:ℂ),mul_div_cancel_right₀ _ hSin]

/-- The reflected Gamma product in the left-contour integral. -/
@[expose] noncomputable def logGammaLeftProduct {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (w : Fin d → ℂ) : ℂ :=
  ∏ i, Complex.exp ((log r:ℂ)*w i)*
    (∏ j, Complex.Gamma ((ν j:ℂ)-w i)*Complex.Gamma ((α j:ℂ)-w i))

/-- The finite Cauchy denominators and reciprocal Gamma factors combine
pointwise to the reflected Gamma product. -/
theorem logGammaCauchyIntegrand_eq_leftProduct {n : ℕ} (α ν : Fin (n+1) → ℝ) (r a : ℝ)
    (hα : Function.Injective α) (ha : ∀ j, α j-1 < a ∧ a < α j) (ξ : Fin (n+1) → ℝ) :
    logGammaCauchyIntegrand α ν r a ξ =
      ((-(π:ℂ))^(n+1)) * gammaSinePairProduct (fun i ↦ (α i:ℂ)) *
        gammaSinePairProduct (fun i ↦ (a:ℂ)+(ξ i:ℂ)*Complex.I) *
        (logGammaLeftProduct α ν r (fun i ↦ (a:ℂ)+(ξ i:ℂ)*Complex.I) /
          (-(π:ℂ))^((n+1)*(n+1))) := by
  let x (i : Fin (n+1)) := (a:ℂ)+(ξ i:ℂ)*Complex.I
  let y (i : Fin (n+1)) := (α i:ℂ)
  have hRe (i j : Fin (n+1)) : (x i-y j).re = a-α j := by
    simp [x,y,Complex.sub_re,Complex.add_re,Complex.mul_re]
  have hy : Function.Injective (fun j ↦ Complex.exp (2*(π:ℂ)*y j*Complex.I)) := by
    intro i j h
    have he := exp_two_pi_mul_I_inj_of_strip (z := y i) (w := y j)
      (by simp only [y,Complex.sub_re,Complex.ofReal_re]; linarith [(ha j).1,(ha i).2])
      (by simp only [y,Complex.sub_re,Complex.ofReal_re]; linarith [(ha i).1,(ha j).2]) h
    exact hα (Complex.ofReal_injective he)
  have hxy (i j : Fin (n+1)) : Complex.exp (2*(π:ℂ)*x i*Complex.I) ≠
      Complex.exp (2*(π:ℂ)*y j*Complex.I) := by
    intro h
    have he := exp_two_pi_mul_I_inj_of_strip (z := x i) (w := y j)
      (by rw [hRe]; linarith [(ha j).1]) (by rw [hRe]; linarith [(ha j).2]) h
    have hz := hRe i j
    rw [he,sub_self,Complex.zero_re] at hz
    linarith [(ha j).2]
  have hRatio (i j : Fin (n+1)) :
      (Complex.Gamma (x i-y j))⁻¹/((x i-y j)*Complex.sin ((π:ℂ)*(x i-y j))) =
        Complex.Gamma (y j-x i)/(-(π:ℂ)) := by
    simpa only [neg_sub] using Gamma_inv_div_sine_mul_of_left_strip (z := x i-y j)
      (by rw [hRe]; linarith [(ha j).1]) (by rw [hRe]; linarith [(ha j).2])
  have hProd :
      (∏ i, logGammaMellinFactor α ν r (x i)) /
        (∏ i, ∏ j, (x i-y j)*Complex.sin ((π:ℂ)*(x i-y j))) =
      logGammaLeftProduct α ν r x/(-(π:ℂ))^((n+1)*(n+1)) := by
    have hRow (i : Fin (n+1)) :
        logGammaMellinFactor α ν r (x i) /
          (∏ j, (x i-y j)*Complex.sin ((π:ℂ)*(x i-y j))) =
        (Complex.exp ((log r:ℂ)*x i)*(∏ j, Complex.Gamma ((ν j:ℂ)-x i)*Complex.Gamma (y j-x i))) /
          (-(π:ℂ))^(n+1) := by
      change (Complex.exp ((log r:ℂ)*x i)*(∏ j, Complex.Gamma ((ν j:ℂ)-x i))*
        (∏ j, (Complex.Gamma (x i-y j))⁻¹)) / _ = _
      rw [mul_div_assoc,← prod_div_distrib]
      simp_rw [hRatio]
      rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← mul_div_assoc,prod_mul_distrib,mul_assoc]
    rw [← prod_div_distrib]
    simp_rw [hRow]
    rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]
    rfl
  change (Matrix.of fun i j ↦ (x j-y i)⁻¹).det *
    (Matrix.of fun i j ↦ (π:ℂ)/Complex.sin ((π:ℂ)*(y i-x j))).det *
    (∏ j, logGammaMellinFactor α ν r (x j)) = _
  rw [det_cauchy_mul_sine_eq_pairProduct x y hy hxy,div_mul_eq_mul_div,mul_div_assoc, hProd]
  ring

/-- The pair product on a vertical line is the unnormalized Sklyanin
weight, with one factor of `-π` per increasing pair. -/
theorem gammaSinePairProduct_vertical {d : ℕ} (a : ℝ) (ξ : Fin d → ℝ) :
    gammaSinePairProduct (fun i ↦ (a:ℂ)+(ξ i:ℂ)*Complex.I) =
      (-(π:ℂ))^(spectrumPairs d).card *
        ((∏ p : Fin d × Fin d, if p.1 = p.2 then 1 else
          ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹):ℝ) := by
  rw [whittakerSklyanin_ordered_gamma_product,Complex.ofReal_prod]
  unfold gammaSinePairProduct
  rw [← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [show (a:ℂ)+(ξ p.2:ℂ)*Complex.I-((a:ℂ)+(ξ p.1:ℂ)*Complex.I) =
      (((ξ p.2-ξ p.1:ℝ):ℂ)*Complex.I) by rw [Complex.ofReal_sub]; ring]
  rw [← mul_assoc (π:ℂ),← Complex.ofReal_mul,Complex.sin_mul_I,← Complex.ofReal_sinh,
    Complex.ofReal_div,Complex.ofReal_mul]
  rw [show ((ξ p.2-ξ p.1:ℝ):ℂ)*Complex.I*
      ((sinh (π*(ξ p.2-ξ p.1)):ℂ)*Complex.I) =
      (((ξ p.2-ξ p.1:ℝ):ℂ)*(sinh (π*(ξ p.2-ξ p.1)):ℂ))*(Complex.I*Complex.I) by ring,
    Complex.I_mul_I]
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]

private theorem inv_Gamma_pair_of_strip {z : ℂ} (hL : -1 < z.re) (hU : z.re < 1) (hz : z ≠ 0) :
    (Complex.Gamma z)⁻¹*(Complex.Gamma (-z))⁻¹ = z*Complex.sin ((π:ℂ)*z)/(-(π:ℂ)) := by
  have hG : Complex.Gamma (-z) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have he := congrArg Complex.re hm
    simp only [Complex.neg_re,Complex.natCast_re] at he
    cases m with
    | zero => exact hz (neg_eq_zero.mp (by simpa using hm))
    | succ m =>
      rw [Nat.cast_succ] at he
      linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Gamma_inv_eq_reflection_in_strip hL hU,show 1-z = -z+1 by ring,
    Complex.Gamma_add_one _ (neg_ne_zero.mpr hz)]
  rw [show (-(z)*Complex.Gamma (-z)*Complex.sin ((π:ℂ)*z)/(π:ℂ))*(Complex.Gamma (-z))⁻¹ =
    ((-(z)*Complex.sin ((π:ℂ)*z))/(π:ℂ))*(Complex.Gamma (-z)*(Complex.Gamma (-z))⁻¹) by ring,
    mul_inv_cancel₀ hG,mul_one,neg_mul,neg_div,div_neg]

/-- The row normalization contains exactly the sine pair product of the
real row nodes. -/
theorem gammaSinePairProduct_real_nodes {d : ℕ} (α : Fin d → ℝ) (hα : Function.Injective α)
    (hW : ∀ i j, α i-α j < 1) :
    gammaSinePairProduct (fun i ↦ (α i:ℂ)) =
      (-(π:ℂ))^(spectrumPairs d).card *
        (∏ i, ∏ j ∈ univ.erase i, (Complex.Gamma ((α i:ℂ)-(α j:ℂ)))⁻¹) := by
  let F (p : Fin d × Fin d) := if p.1 = p.2 then (1:ℂ) else (Complex.Gamma ((α p.1:ℂ)-(α p.2:ℂ)))⁻¹
  have hd (i : Fin d) : F (i,i) = 1 := by simp [F]
  have he := prod_all_pairs_eq_prod_spectrumPairs F hd
  rw [Fintype.prod_prod_type] at he
  have hrow (i : Fin d) : (∏ j, F (i,j)) = ∏ j ∈ univ.erase i, (Complex.Gamma ((α i:ℂ)-(α j:ℂ)))⁻¹ := by
    rw [← prod_erase_mul univ (fun j ↦ F (i,j)) (mem_univ i),hd,mul_one]
    apply prod_congr rfl
    intro j hj
    simp only [F,ite_eq_right (mem_erase.mp hj).1.symm]
  simp_rw [hrow] at he
  rw [he]
  unfold gammaSinePairProduct
  rw [← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hp' : p.1 < p.2 := by simpa [spectrumPairs] using hp
  let z := (α p.2:ℂ)-(α p.1:ℂ)
  have hz : z ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (hα.ne hp'.ne.symm))
  simp only [F,Prod.swap,ite_eq_right hp'.ne,ite_eq_right hp'.ne.symm]
  rw [show (α p.1:ℂ)-(α p.2:ℂ) = -z by unfold z; ring,mul_comm (Complex.Gamma (-z))⁻¹,
    inv_Gamma_pair_of_strip (z := z) (by dsimp [z]; simp; linarith [hW p.1 p.2])
      (by simpa [z,Complex.sub_re] using hW p.2 p.1) hz]
  change z*Complex.sin ((π:ℂ)*z) = -(π:ℂ)*(z*Complex.sin ((π:ℂ)*z)/(-(π:ℂ)))
  exact (mul_div_cancel₀ _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr pi_ne_zero))).symm

end HalfSpaceKPZ.Polymer
