module

public import HalfSpaceKPZ.Polymer.OConnellYorBinomialWeightedAtoms
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # The binomial generating identity for the Krawtchouk polynomials -/

noncomputable section

public section

open Finset Polynomial

namespace HalfSpaceKPZ.Polymer

/-- The generating polynomial of the Krawtchouk coefficients at a fixed level. -/
@[expose] def oyKrawtchoukGenerating {R : Type*} [CommRing R] (K x : ℕ) (p z : R) : R :=
  (1+(1-p)*z)^x * (1-p*z)^(K-x)

/-- The product of two generating polynomials has a particularly simple
binomial expectation, valid over any commutative ring. -/
theorem sum_binomial_oyKrawtchoukGenerating_mul {R : Type*} [CommRing R]
    (K : ℕ) (p z w : R) :
    (∑ x ∈ range (K+1), (K.choose x:R)*p^x*(1-p)^(K-x)*
      (oyKrawtchoukGenerating K x p z * oyKrawtchoukGenerating K x p w)) =
        (1+p*(1-p)*z*w)^K := by
  let A := p*((1+(1-p)*z)*(1+(1-p)*w))
  let B := (1-p)*((1-p*z)*(1-p*w))
  have hAB : A+B = 1+p*(1-p)*z*w := by unfold A B; ring
  rw [← hAB,add_pow]
  apply Finset.sum_congr rfl
  intro x _
  simp only [oyKrawtchoukGenerating,A,B,mul_pow]
  ring

/-- The unnormalized Krawtchouk polynomial value at a level, as the
coefficient of the generating polynomial. -/
@[expose] def oyKrawtchoukValue (K d x : ℕ) (p : ℝ) : ℝ :=
  (oyKrawtchoukGenerating K x (Polynomial.C p) Polynomial.X).coeff d

theorem coeff_one_add_C_mul_X_pow {R : Type*} [CommRing R] (a : R) (K e : ℕ) :
    ((1+Polynomial.C a*Polynomial.X)^K).coeff e = (K.choose e:R)*a^e := by
  rw [add_comm,add_pow,Polynomial.finsetSum_coeff]
  simp only [mul_pow,one_pow,mul_one,← map_pow,← map_natCast (Polynomial.C : R →+* R[X]),
    Polynomial.coeff_mul_C,Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single e]
  · simp only [ite_true,mul_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    have hn : K < e := by simpa only [mem_range,Nat.lt_succ_iff,not_le] using h
    simp only [Nat.choose_eq_zero_of_lt hn,Nat.cast_zero,mul_zero]

/-- The Krawtchouk values are orthogonal under the binomial weights,
with squared norm `(K.choose d) * (p*(1-p))^d` at degree `d`. -/
theorem sum_oyBinomialCutAtom_mul_krawtchouk (K d e : ℕ) (p : ℝ) :
    (∑ x ∈ range (K+1), oyBinomialCutAtom K x p * oyKrawtchoukValue K d x p *
      oyKrawtchoukValue K e x p) = if d = e then (K.choose e:ℝ)*(p*(1-p))^e else 0 := by
  let R := Polynomial ℝ
  let S := Polynomial R
  let G (x : ℕ) : R := oyKrawtchoukGenerating K x (Polynomial.C p) Polynomial.X
  let P : S := Polynomial.C (Polynomial.C p)
  let z : S := Polynomial.C Polynomial.X
  let w : S := Polynomial.X
  let a : R := Polynomial.C (p*(1-p))*Polynomial.X
  let M : R →+* S := Polynomial.mapRingHom Polynomial.C
  have mC (r : ℝ) : M (Polynomial.C r) = Polynomial.C (Polynomial.C r) :=
    Polynomial.map_C (Polynomial.C : ℝ →+* R)
  have mX : M Polynomial.X = Polynomial.X := Polynomial.map_X _
  have hZ (x : ℕ) : oyKrawtchoukGenerating K x P z = Polynomial.C (G x) := by
    simp only [oyKrawtchoukGenerating,P,z,G,map_mul,map_pow,map_add,map_sub,map_one]
  have hW (x : ℕ) : oyKrawtchoukGenerating K x P w = M (G x) := by
    simp only [oyKrawtchoukGenerating,P,w,G,map_mul,map_pow,map_add,map_sub,map_one,mC,mX]
  have hP (x : ℕ) : (K.choose x:S)*P^x*(1-P)^(K-x) = Polynomial.C (Polynomial.C (oyBinomialCutAtom K x p)) := by
    simp only [oyBinomialCutAtom,P,map_mul,map_pow,map_sub,map_one,map_natCast]
  have hA : P*(1-P)*z*w = Polynomial.C a*Polynomial.X := by
    simp only [P,z,w,a,map_mul,map_sub,map_one]
  have h : (∑ x ∈ range (K+1), Polynomial.C (Polynomial.C (oyBinomialCutAtom K x p))*
      (Polynomial.C (G x)*M (G x))) = (1+Polynomial.C a*Polynomial.X)^K := by
    rw [← hA,← sum_binomial_oyKrawtchoukGenerating_mul K P z w]
    apply Finset.sum_congr rfl
    intro x _
    rw [hP,hZ,hW]
  have hMC (x : ℕ) : (M (G x)).coeff e = Polynomial.C ((G x).coeff e) :=
    Polynomial.coeff_map (Polynomial.C : ℝ →+* R) e
  have hTerm (x : ℕ) : (Polynomial.C (Polynomial.C (oyBinomialCutAtom K x p))*
      (Polynomial.C (G x)*M (G x))).coeff e =
    Polynomial.C (oyBinomialCutAtom K x p)*(G x*Polynomial.C ((G x).coeff e)) := by
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,hMC]
  have hOuter := congrArg (fun V : S ↦ V.coeff e) h
  change (∑ x ∈ range (K+1), Polynomial.C (Polynomial.C (oyBinomialCutAtom K x p))*
    (Polynomial.C (G x)*M (G x))).coeff e = _ at hOuter
  rw [Polynomial.finsetSum_coeff,coeff_one_add_C_mul_X_pow a K e] at hOuter
  simp_rw [hTerm] at hOuter
  have hb := congrArg (fun V : R ↦ V.coeff d) hOuter
  change (∑ x ∈ range (K+1), Polynomial.C (oyBinomialCutAtom K x p)*(G x*Polynomial.C ((G x).coeff e))).coeff d =
    (((K.choose e:R)*a^e).coeff d) at hb
  rw [Polynomial.finsetSum_coeff] at hb
  have hInner (x : ℕ) : (Polynomial.C (oyBinomialCutAtom K x p)*(G x*Polynomial.C ((G x).coeff e))).coeff d =
      oyBinomialCutAtom K x p*((G x).coeff d*(G x).coeff e) := by
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_mul_C]
  simp_rw [hInner] at hb
  have ha : ((K.choose e:R)*a^e).coeff d =
      if d = e then (K.choose e:ℝ)*(p*(1-p))^e else 0 := by
    simp only [a,mul_pow,← map_pow,← map_natCast (Polynomial.C : ℝ →+* R),← map_mul,← mul_assoc]
    exact Polynomial.coeff_C_mul_X_pow _ _ _
  rw [ha] at hb
  simpa only [G,oyKrawtchoukValue,mul_assoc] using hb

end HalfSpaceKPZ.Polymer
