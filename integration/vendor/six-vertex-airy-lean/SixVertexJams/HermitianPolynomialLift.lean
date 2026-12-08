import SixVertexJams.HermitianRadialLaplacian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Symmetric polynomials of the spectrum lift to the matrix coordinates
-/

namespace SixVertexJams.Dyson

open Matrix Complex
open scoped BigOperators ComplexConjugate

noncomputable section

private def upperEntryPolynomial {n : ℕ} (i j : Fin n) (h : i < j) (sign : ℂ) :
    MvPolynomial (HermitianCoordinate n) ℂ :=
  MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
    (MvPolynomial.X (.inr (⟨(i,j),h⟩,false)) +
      MvPolynomial.C sign * MvPolynomial.X (.inr (⟨(i,j),h⟩,true)))

private def entryPolynomial {n : ℕ} (i j : Fin n) : MvPolynomial (HermitianCoordinate n) ℂ :=
  if h : i < j then upperEntryPolynomial i j h Complex.I else
    if h : j < i then upperEntryPolynomial j i h (-Complex.I) else MvPolynomial.X (.inl i)

private theorem eval_upperEntryPolynomial {n : ℕ} (z : HermitianCoordinate n → ℝ)
    (i j : Fin n) (h : i < j) (sgn : ℂ) :
    MvPolynomial.eval (fun k => (z k : ℂ)) (upperEntryPolynomial i j h sgn) =
      ((z (.inr (⟨(i,j),h⟩,false)) : ℂ) + sgn*(z (.inr (⟨(i,j),h⟩,true)) : ℂ)) /
        (Real.sqrt 2 : ℝ) := by
  simp only [upperEntryPolynomial,map_mul,map_add,MvPolynomial.eval_C,MvPolynomial.eval_X]
  ring

private theorem eval_entryPolynomial {n : ℕ} (z : HermitianCoordinate n → ℝ) (i j : Fin n) :
    MvPolynomial.eval (fun k => (z k : ℂ)) (entryPolynomial i j) =
      (hermitianOfCoordinates z).val i j := by
  rcases lt_trichotomy i j with h | h | h
  · simp only [entryPolynomial,hermitianOfCoordinates,dif_pos h,eval_upperEntryPolynomial,upperHemCoords]
  · subst j
    simp [entryPolynomial,hermitianOfCoordinates]
  · simp only [entryPolynomial,hermitianOfCoordinates,dif_neg h.not_gt,dif_pos h,
      eval_upperEntryPolynomial,upperHemCoords]
    simp [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]

/-- Coefficientwise real part of a complex multivariate polynomial. -/
private def realCoefficientPart {ι : Type*} (p : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  Finsupp.sum p.coeff fun d a => MvPolynomial.monomial d a.re

private theorem eval_realCoefficientPart {ι : Type*} (p : MvPolynomial ι ℂ) (z : ι → ℝ) :
    MvPolynomial.eval z (realCoefficientPart p) =
      (MvPolynomial.eval (fun i => (z i : ℂ)) p).re := by
  classical
  unfold realCoefficientPart Finsupp.sum
  simp only [map_sum,MvPolynomial.eval_monomial]
  change _ = (MvPolynomial.eval₂ (RingHom.id ℂ) (fun i => (z i : ℂ)) p).re
  simp only [MvPolynomial.eval₂_eq,RingHom.id_apply,Complex.re_sum,Finsupp.prod]
  apply Finset.sum_congr rfl
  intro d _
  simp_rw [← Complex.ofReal_pow]
  rw [← Complex.ofReal_prod]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private def characteristicCoefficientPolynomial {n : ℕ} (k : ℕ) :
    MvPolynomial (HermitianCoordinate n) ℝ :=
  realCoefficientPart
    (MvPolynomial.bind₁ (fun ij : Fin n × Fin n => entryPolynomial ij.1 ij.2)
      ((Matrix.charpoly.univ ℂ (Fin n)).coeff k))

private theorem eval_characteristicCoefficientPolynomial {n : ℕ} (z : HermitianCoordinate n → ℝ) (k : ℕ) :
    MvPolynomial.eval z (characteristicCoefficientPolynomial k) =
      (((hermitianOfCoordinates z).val.charpoly).coeff k).re := by
  unfold characteristicCoefficientPolynomial
  rw [eval_realCoefficientPart]
  change (MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i => (z i : ℂ)) (MvPolynomial.bind₁
    (fun ij : Fin n × Fin n => entryPolynomial ij.1 ij.2)
    ((Matrix.charpoly.univ ℂ (Fin n)).coeff k))).re = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  have h : (fun ij : Fin n × Fin n => MvPolynomial.eval₂Hom (RingHom.id ℂ)
      (fun i => (z i : ℂ)) (entryPolynomial ij.1 ij.2)) =
      fun ij => (hermitianOfCoordinates z).val ij.1 ij.2 :=
    funext fun ij => eval_entryPolynomial z ij.1 ij.2
  rw [h,Matrix.charpoly.univ_coeff_eval₂Hom]
  rfl

theorem charpoly_eq_finiteIncreasingEigenvalues {n : ℕ} (A : HermitianMatrix (Fin n)) :
    A.val.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (finiteIncreasingEigenvalues A i : ℂ)) := by
  rw [charpoly_eq_sortedEigenvalues]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fin.revPerm.trans (finCongr (Fintype.card_fin n))
  apply Fintype.prod_equiv e
  intro i
  have he : finiteIncreasingEigenvalues A (e i) = sortedEigenvalues A i := by
    simp only [finiteIncreasingEigenvalues, increasingEigenvalues, e, Equiv.trans_apply,
      Equiv.symm_apply_apply,Fin.revPerm_apply,Fin.rev_rev]
  rw [he]

private theorem charpoly_coeff_eq_esymm_finiteIncreasingEigenvalues {n : ℕ}
    (A : HermitianMatrix (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (A.val.charpoly.coeff (n-k)).re = (-1 : ℝ)^k *
      MvPolynomial.eval (finiteIncreasingEigenvalues A) (MvPolynomial.esymm (Fin n) ℝ k) := by
  classical
  let x := finiteIncreasingEigenvalues A
  have hP : A.val.charpoly = ∏ i : Fin n, (Polynomial.X + Polynomial.C (-(x i : ℂ))) := by
    rw [charpoly_eq_finiteIncreasingEigenvalues]
    apply Finset.prod_congr rfl
    intro i _
    rw [(Polynomial.C : ℂ →+* Polynomial ℂ).map_neg, sub_eq_add_neg]
  rw [hP]
  have hBound : n-k ≤ (Finset.univ : Finset (Fin n)).card := by simp
  rw [Finset.prod_X_add_C_coeff _ _ hBound,Finset.card_univ,Fintype.card_fin,
    Nat.sub_sub_self hk,Complex.re_sum]
  unfold MvPolynomial.esymm
  simp only [map_sum,map_prod,MvPolynomial.eval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hCard : T.card = k := (Finset.mem_powersetCard.mp hT).2
  simp only [← Complex.ofReal_neg,← Complex.ofReal_prod,Complex.ofReal_re]
  simp_rw [show ∀ i : Fin n, -x i = (-1 : ℝ)*(x i) by simp]
  rw [Finset.prod_mul_distrib,Finset.prod_const,hCard]

private def elementaryEigenvaluePolynomial (n : ℕ) (i : Fin n) :
    MvPolynomial (HermitianCoordinate n) ℝ :=
  MvPolynomial.C ((-1 : ℝ)^(i.val+1)) *
    characteristicCoefficientPolynomial (n-(i.val+1))

private theorem eval_elementaryEigenvaluePolynomial {n : ℕ} (z : HermitianCoordinate n → ℝ) (i : Fin n) :
    MvPolynomial.eval z (elementaryEigenvaluePolynomial n i) =
      MvPolynomial.eval (finiteIncreasingEigenvalues (hermitianOfCoordinates z))
        (MvPolynomial.esymm (Fin n) ℝ (i.val+1)) := by
  unfold elementaryEigenvaluePolynomial
  rw [map_mul, MvPolynomial.eval_C, eval_characteristicCoefficientPolynomial,
    charpoly_coeff_eq_esymm_finiteIncreasingEigenvalues _ (Nat.succ_le_of_lt i.isLt)]
  rw [← mul_assoc,← pow_add,show i.val+1+(i.val+1)=2*(i.val+1) by omega,pow_mul]
  norm_num

private def elementaryRepresentation {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    MvPolynomial (Fin n) ℝ :=
  (MvPolynomial.esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n)).symm ⟨p,hp⟩

private theorem aeval_elementaryRepresentation {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℝ (i.val+1))
      (elementaryRepresentation p hp) = p := by
  simpa only [elementaryRepresentation,MvPolynomial.esymmAlgEquiv_apply,
    MvPolynomial.esymmAlgHom_apply] using
    congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n)).apply_symm_apply
      (⟨p,hp⟩ : MvPolynomial.symmetricSubalgebra (Fin n) ℝ))

/-- The lift of a symmetric spectrum polynomial to the normalized real
coordinates of the Hermitian matrix. -/
def hermitianLiftPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    MvPolynomial (HermitianCoordinate n) ℝ :=
  MvPolynomial.bind₁ (elementaryEigenvaluePolynomial n) (elementaryRepresentation p hp)

theorem eval_hermitianLiftPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (z : HermitianCoordinate n → ℝ) :
    MvPolynomial.eval z (hermitianLiftPolynomial p hp) =
      MvPolynomial.eval (finiteIncreasingEigenvalues (hermitianOfCoordinates z)) p := by
  let x := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  change MvPolynomial.aeval z (hermitianLiftPolynomial p hp) = MvPolynomial.aeval x p
  unfold hermitianLiftPolynomial
  rw [MvPolynomial.aeval_bind₁]
  have h : (fun i => MvPolynomial.aeval z (elementaryEigenvaluePolynomial n i)) =
      fun i : Fin n => MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℝ (i.val+1)) :=
    funext (eval_elementaryEigenvaluePolynomial z)
  rw [h,← MvPolynomial.aeval_bind₁, ← MvPolynomial.aeval_eq_bind₁,
    aeval_elementaryRepresentation]

theorem eval_hermitianLiftPolynomial_eq_spectralFunction {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (fun z => MvPolynomial.eval z (hermitianLiftPolynomial p hp)) =
      hermitianSpectralFunction (fun x => MvPolynomial.eval x p) :=
  funext (eval_hermitianLiftPolynomial p hp)

end

end SixVertexJams.Dyson
