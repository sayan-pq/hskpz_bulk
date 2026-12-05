module

public import HalfSpaceKPZ.Polymer.ACQCauchyGammaProduct

/-! # Determinant of the first right-hand Barnes residues -/

public section

open Finset Matrix Real

namespace HalfSpaceKPZ.Polymer

/-- Rotations, centered so that the product of their phase factors is one. -/
@[expose] noncomputable def whittakerBarnesRotation {n : ℕ} (i : Fin (n+1)) : ℝ :=
  π*((n:ℝ)-2*(i.val:ℝ))

/-- The reflection factors left by the right-hand residues at a fixed node. -/
@[expose] noncomputable def whittakerBarnesNodeGamma {n : ℕ} (b : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℂ :=
  ∏ j ∈ univ.erase i, Complex.Gamma ((b j:ℂ)-(b i:ℂ))

private theorem exp_neg_two_sub_eq_sin (x y : ℝ) :
    Complex.exp (-2*(π:ℂ)*(y:ℂ)*Complex.I)-Complex.exp (-2*(π:ℂ)*(x:ℂ)*Complex.I) =
      (-2*Complex.I)*Complex.sin ((π:ℂ)*((y:ℂ)-(x:ℂ)))*
        Complex.exp (-(π:ℂ)*((x:ℂ)+(y:ℂ))*Complex.I) := by
  let z := (π:ℂ)*((y:ℂ)-(x:ℂ))
  let q := -(π:ℂ)*((x:ℂ)+(y:ℂ))*Complex.I
  have h₁ : -(z)*Complex.I+q =
      -2*(π:ℂ)*(y:ℂ)*Complex.I := by ring
  have h₂ : z*Complex.I+q =
      -2*(π:ℂ)*(x:ℂ)*Complex.I := by ring
  calc
    _ = (Complex.exp (-z*Complex.I)-Complex.exp (z*Complex.I))*Complex.exp q := by
      rw [sub_mul,← Complex.exp_add,← Complex.exp_add,h₁,h₂]
    _ = _ := by
      change _ = (-2*Complex.I)*Complex.sin z*Complex.exp q
      unfold Complex.sin
      have hC : (-2*Complex.I)*(Complex.I/2) = 1 := calc
        _ = -(Complex.I*Complex.I) := by ring
        _ = _ := by rw [Complex.I_mul_I,neg_neg]
      linear_combination -(Complex.exp (-z*Complex.I)-Complex.exp (z*Complex.I))*Complex.exp q*hC

private theorem det_whittakerBarnes_exponentials {n : ℕ} (b : Fin (n+1) → ℝ) :
    (Matrix.of fun i j : Fin (n+1) ↦ Complex.exp ((whittakerBarnesRotation i:ℂ)*(b j:ℂ)*Complex.I)).det =
      (-2*Complex.I)^(spectrumPairs (n+1)).card *
        ∏ p ∈ spectrumPairs (n+1), Complex.sin ((π:ℂ)*((b p.2:ℂ)-(b p.1:ℂ))) := by
  let v (i : Fin (n+1)) := Complex.exp (-2*(π:ℂ)*(b i:ℂ)*Complex.I)
  let w (i : Fin (n+1)) := Complex.exp ((π:ℂ)*(n:ℂ)*(b i:ℂ)*Complex.I)
  have hE (i j : Fin (n+1)) : Complex.exp ((whittakerBarnesRotation i:ℂ)*(b j:ℂ)*Complex.I) =
      w j*v j^i.val := by
    dsimp only [w,v]
    rw [← Complex.exp_natCast_mul,← Complex.exp_add]
    congr 1
    simp only [whittakerBarnesRotation,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    ring
  simp_rw [hE]
  have hdet := Matrix.det_mul_row w (Matrix.vandermonde v).transpose
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply] at hdet
  rw [hdet,
    Matrix.det_transpose,Matrix.det_vandermonde,← prod_spectrumPairs_eq_iterated (fun p ↦ v p.2-v p.1)]
  simp_rw [v,exp_neg_two_sub_eq_sin]
  have hW : (∏ j, w j) = Complex.exp ((π:ℂ)*(n:ℂ)*(∑ j, (b j:ℂ))*Complex.I) := by
    simp_rw [w,← Complex.exp_sum,← sum_mul,← mul_sum]
  rw [hW,prod_mul_distrib,prod_mul_distrib,prod_const,← Complex.exp_sum,
    show (∑ p ∈ spectrumPairs (n+1), -(π:ℂ)*((b p.1:ℂ)+(b p.2:ℂ))*Complex.I) =
      -((π:ℂ)*(n:ℂ)*(∑ j, (b j:ℂ))*Complex.I) by
        simp only [← sum_mul,← mul_sum,← Complex.ofReal_add,← Complex.ofReal_sum,
          sum_spectrumPairs_coordinates,Complex.ofReal_mul,Complex.ofReal_natCast]
        ring]
  rw [show ∀ z X : ℂ, Complex.exp z * (X * Complex.exp (-z)) = X from fun z X ↦ by
    rw [mul_left_comm,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]]

/-- The determinant of the first right-hand residues has the exact Barnes
normalization. Every Gamma factor between right nodes cancels by reflection. -/
theorem det_whittakerBarnes_firstResidues {n : ℕ} (a b : Fin (n+1) → ℝ)
    (hb : Function.Injective b) (hStrip : ∀ i j, b i-b j < 1) :
    (Matrix.of fun k p : Fin (n+1) ↦ ∑ i : Fin (n+1),
      Complex.exp ((whittakerBarnesRotation k:ℂ)*(b i:ℂ)*Complex.I)*(b i:ℂ)^p.val*
        ((∏ j, Complex.Gamma ((a j:ℂ)+(b i:ℂ)))*whittakerBarnesNodeGamma b i)).det =
      (2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card*
        ∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma ((a j:ℂ)+(b i:ℂ)) := by
  let B (i : Fin (n+1)) := ∏ j : Fin (n+1), Complex.Gamma ((a j:ℂ)+(b i:ℂ))
  let G (i : Fin (n+1)) := whittakerBarnesNodeGamma b i
  let E := Matrix.of fun k i : Fin (n+1) ↦ Complex.exp ((whittakerBarnesRotation k:ℂ)*(b i:ℂ)*Complex.I)
  let V := Matrix.vandermonde (fun i : Fin (n+1) ↦ (b i:ℂ))
  have hM : (Matrix.of fun k p : Fin (n+1) ↦ ∑ i : Fin (n+1),
      Complex.exp ((whittakerBarnesRotation k:ℂ)*(b i:ℂ)*Complex.I)*(b i:ℂ)^p.val*(B i*G i)) =
      E*(Matrix.of fun i p ↦ (B i*G i)*V i p) := by
    ext k p
    simp only [Matrix.of_apply,Matrix.mul_apply,E,V,Matrix.vandermonde_apply]
    exact sum_congr rfl fun i _ ↦ by ring
  change (Matrix.of fun k p : Fin (n+1) ↦ ∑ i : Fin (n+1),
      Complex.exp ((whittakerBarnesRotation k:ℂ)*(b i:ℂ)*Complex.I)*(b i:ℂ)^p.val*(B i*G i)).det = _
  rw [hM,Matrix.det_mul,Matrix.det_mul_column,prod_mul_distrib]
  have hV : V.det = ∏ p ∈ spectrumPairs (n+1), ((b p.2:ℂ)-(b p.1:ℂ)) := by
    dsimp only [V]
    rw [Matrix.det_vandermonde,prod_spectrumPairs_eq_iterated]
  have hEV : E.det*V.det = (-2*Complex.I)^(spectrumPairs (n+1)).card*
      gammaSinePairProduct (fun i ↦ (b i:ℂ)) := by
    dsimp only [E]
    rw [det_whittakerBarnes_exponentials,hV,gammaSinePairProduct]
    rw [mul_assoc,mul_comm (∏ p ∈ spectrumPairs (n+1), Complex.sin ((π:ℂ)*((b p.2:ℂ)-(b p.1:ℂ)))),
      ← prod_mul_distrib]
  have hG : ∏ i, G i = (∏ i : Fin (n+1), ∏ j ∈ univ.erase i,
      (Complex.Gamma ((b i:ℂ)-(b j:ℂ)))⁻¹)⁻¹ := by
    simp only [G,whittakerBarnesNodeGamma,prod_inv_distrib,inv_inv]
    let R (p : Fin (n+1) × Fin (n+1)) := if p.1 = p.2 then (1:ℂ) else
      Complex.Gamma ((b p.1:ℂ)-(b p.2:ℂ))
    have h (s : Bool) : (∏ p, if s then R p.swap else R p) =
        ∏ i : Fin (n+1), ∏ j ∈ univ.erase i, if s then Complex.Gamma ((b j:ℂ)-(b i:ℂ)) else
          Complex.Gamma ((b i:ℂ)-(b j:ℂ)) := by
      rw [Fintype.prod_prod_type]
      apply prod_congr rfl
      intro i _
      rw [← prod_erase_mul _ _ (mem_univ i)]
      simp only [R,Prod.swap,ite_true,ite_self,mul_one]
      exact prod_congr rfl (fun j hj ↦ by simp [(mem_erase.mp hj).1,(mem_erase.mp hj).1.symm])
    have he : (∏ p : Fin (n+1) × Fin (n+1), R p.swap) = ∏ p, R p :=
      (Equiv.prodComm (Fin (n+1)) (Fin (n+1))).bijective.prod_comp R
    exact (by simpa only [ite_true] using (h true).symm : _ = ∏ p : Fin (n+1) × Fin (n+1), R p.swap).trans
      (he.trans (by simpa only [Bool.false_eq_true,ite_false] using h false))
  have hG0 : (∏ i : Fin (n+1), ∏ j ∈ univ.erase i,
      (Complex.Gamma ((b i:ℂ)-(b j:ℂ)))⁻¹) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦ inv_ne_zero ?_
    apply Complex.Gamma_ne_zero
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at hre
    cases m with
    | zero =>
      simp only [Nat.cast_zero,neg_zero] at hre
      exact (mem_erase.mp hj).1 (hb (sub_eq_zero.mp hre).symm)
    | succ m =>
      rw [Nat.cast_succ] at hre
      linarith [hStrip j i, Nat.cast_nonneg (α := ℝ) m]
  calc
    _ = (E.det*V.det)*(∏ i, G i)*(∏ i, B i) := by ring
    _ = _ := by
      rw [hEV,gammaSinePairProduct_real_nodes b hb hStrip,hG]
      simp only [← mul_assoc,← mul_pow]
      rw [show (-2*Complex.I)*(-(π:ℂ)) = 2*(π:ℂ)*Complex.I by ring]
      rw [mul_assoc _ _ (_⁻¹),mul_inv_cancel₀ hG0,mul_one]

end HalfSpaceKPZ.Polymer
