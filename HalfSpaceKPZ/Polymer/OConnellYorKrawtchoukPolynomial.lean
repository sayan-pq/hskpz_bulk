module

public import HalfSpaceKPZ.Polymer.OConnellYorKrawtchouk
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Monic polynomials for the binomial bridge ensemble -/

noncomputable section

public section

open Finset Polynomial

namespace HalfSpaceKPZ.Polymer

/-- The Krawtchouk polynomial on the spatial coordinate, multiplied by
the degree factorial to make it monic. -/
@[expose] def oyMonicKrawtchouk (K d : ℕ) (p : ℝ) : ℝ[X] :=
  ∑ i ∈ range (d+1), Polynomial.C ((d.choose i:ℝ)*(1-p)^i*(-p)^(d-i)) *
    (descPochhammer ℝ i * (descPochhammer ℝ (d-i)).comp (Polynomial.C (K:ℝ)-Polynomial.X))

/-- At a level in the binomial support the monic polynomial matches the
coefficient normalization of the Krawtchouk generating function. -/
theorem eval_oyMonicKrawtchouk {K d x : ℕ} (hx : x ≤ K) (p : ℝ) :
    (oyMonicKrawtchouk K d p).eval (x:ℝ) = (d.factorial:ℝ)*oyKrawtchoukValue K d x p := by
  have he : (1-Polynomial.C p*Polynomial.X : ℝ[X]) = 1+Polynomial.C (-p)*Polynomial.X := by simp [sub_eq_add_neg]
  have hf : (1 : ℝ[X])-Polynomial.C p = Polynomial.C (1-p) := by simp
  have hX : (K:ℝ)-(x:ℝ) = ((K-x:ℕ):ℝ) := (Nat.cast_sub hx).symm
  unfold oyMonicKrawtchouk oyKrawtchoukValue oyKrawtchoukGenerating
  rw [he,hf,Polynomial.eval_finsetSum,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_sub,
    Polynomial.eval_X,hX,descPochhammer_eval_eq_descFactorial,coeff_one_add_C_mul_X_pow,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hFact : (d.choose i:ℝ)*(i.factorial:ℝ)*((d-i).factorial:ℝ) = (d.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hid
  calc
    _ = ((d.choose i:ℝ)*(i.factorial:ℝ)*((d-i).factorial:ℝ)) *
        ((x.choose i:ℝ)*(1-p)^i * (((K-x).choose (d-i):ℝ)*(-p)^(d-i))) := by ring
    _ = _ := by rw [hFact]

end HalfSpaceKPZ.Polymer
