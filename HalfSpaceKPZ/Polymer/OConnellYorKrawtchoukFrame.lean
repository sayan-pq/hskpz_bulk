module

public import HalfSpaceKPZ.Polymer.OConnellYorKrawtchoukPolynomial
public import HalfSpaceKPZ.Polymer.FredholmFiniteRank
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Finite orthonormal frame of the consecutive Poisson bridge -/

noncomputable section

public section

open Finset Matrix

namespace HalfSpaceKPZ.Polymer

/-- The squared norm of the degree `d` monic polynomial under its binomial law. -/
@[expose] def oyMonicKrawtchoukNormSq (K d : ℕ) (p : ℝ) : ℝ :=
  (d.factorial:ℝ)^2 * (K.choose d:ℝ) * (p*(1-p))^d

theorem oyMonicKrawtchoukNormSq_pos {K d : ℕ} (hd : d ≤ K) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < oyMonicKrawtchoukNormSq K d p := by
  have hF : 0 < (d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hC : 0 < (K.choose d:ℝ) := by exact_mod_cast Nat.choose_pos hd
  exact mul_pos (mul_pos (pow_pos hF _) hC) (pow_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) _)

/-- The weighted evaluation matrix has one row per polynomial degree and
one column per spatial level. -/
@[expose] def oyKrawtchoukFrame (K m : ℕ) (p : ℝ) : Matrix (Fin m) (Fin (K+1)) ℝ :=
  Matrix.of fun i x ↦ (Real.sqrt (oyMonicKrawtchoukNormSq K i.val p))⁻¹ *
    ((oyMonicKrawtchouk K i.val p).eval (x.val:ℝ) * Real.sqrt (oyBinomialCutAtom K x.val p))

theorem oyKrawtchoukFrame_mul_transpose {K m : ℕ} (hm : m ≤ K+1) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) : oyKrawtchoukFrame K m p * (oyKrawtchoukFrame K m p)ᵀ = 1 := by
  ext i j
  let Di := Real.sqrt (oyMonicKrawtchoukNormSq K i.val p)
  let Dj := Real.sqrt (oyMonicKrawtchoukNormSq K j.val p)
  have hi : 0 < oyMonicKrawtchoukNormSq K i.val p :=
    oyMonicKrawtchoukNormSq_pos (by omega) hp
  have hTerm (x : Fin (K+1)) :
      oyKrawtchoukFrame K m p i x * oyKrawtchoukFrame K m p j x =
      (Di⁻¹*Dj⁻¹*((i.val.factorial:ℝ)*(j.val.factorial:ℝ))) *
        (oyBinomialCutAtom K x.val p * oyKrawtchoukValue K i.val x.val p * oyKrawtchoukValue K j.val x.val p) := by
    have hw := Real.sq_sqrt (oyBinomialCutAtom_nonneg K x.val ⟨hp.1.le,hp.2.le⟩)
    calc
      _ = (Di⁻¹*Dj⁻¹*((i.val.factorial:ℝ)*(j.val.factorial:ℝ))) *
          (Real.sqrt (oyBinomialCutAtom K x.val p)^2 * oyKrawtchoukValue K i.val x.val p *
            oyKrawtchoukValue K j.val x.val p) := by
        simp only [oyKrawtchoukFrame,Matrix.of_apply,eval_oyMonicKrawtchouk (Nat.le_of_lt_succ x.isLt),Di,Dj]
        ring
      _ = _ := by rw [hw]
  have hSum : (∑ x : Fin (K+1), oyBinomialCutAtom K x.val p * oyKrawtchoukValue K i.val x.val p *
      oyKrawtchoukValue K j.val x.val p) =
      if i.val = j.val then (K.choose j.val:ℝ)*(p*(1-p))^j.val else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ oyBinomialCutAtom K x p * oyKrawtchoukValue K i.val x p *
      oyKrawtchoukValue K j.val x p)]
    exact sum_oyBinomialCutAtom_mul_krawtchouk K i.val j.val p
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,hTerm,← Finset.mul_sum,hSum]
  by_cases hij : i = j
  · subst j
    rw [Matrix.one_apply_eq,ite_eq_left rfl]
    change Di⁻¹*Di⁻¹*((i.val.factorial:ℝ)*(i.val.factorial:ℝ))*
      ((K.choose i.val:ℝ)*(p*(1-p))^i.val) = 1
    calc
      _ = (Di^2)⁻¹ * oyMonicKrawtchoukNormSq K i.val p := by
        rw [oyMonicKrawtchoukNormSq,← inv_pow]
        ring
      _ = 1 := by rw [show Di^2 = _ from Real.sq_sqrt hi.le,inv_mul_cancel₀ hi.ne']
  · rw [Matrix.one_apply_ne hij,ite_eq_right (fun h ↦ hij (Fin.ext h)),mul_zero]

end HalfSpaceKPZ.Polymer
