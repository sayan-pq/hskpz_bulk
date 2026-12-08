import AggarwalHuang.HeatHalflinePencil

/-!
# Uniqueness of normalized null polynomials for the Gaussian moment pencil
-/

namespace AggarwalHuang

open Set MeasureTheory Polynomial
open SixVertexJams.Dyson

noncomputable section

/-- The null polynomial at a real pencil eigenparameter is unique up to
its leading coefficient. In particular the real kernel has dimension at
most one. -/
theorem heatHalflinePencil_nullPolynomials_cross_eq {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) {p q : Polynomial ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hP : p.natDegree < n) (hQ : q.natDegree < n) (s lam : ℝ)
    (hPi : ∀ i, Integrable (fun z =>
      heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) volume)
    (hQi : ∀ i, Integrable (fun z =>
      heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*q.eval z)) volume)
    (hPz : ∀ i, (∫ z, heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) = 0)
    (hQz : ∀ i, (∫ z, heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*q.eval z)) = 0) :
    C q.leadingCoeff*p = C p.leadingCoeff*q := by
  let P := q.leadingCoeff
  let Q := p.leadingCoeff
  let r := C P*p-C Q*q
  by_contra! h
  have hr : r ≠ 0 := sub_ne_zero.mpr h
  have hDeg : r.natDegree < n := by
    refine (Polynomial.natDegree_lt_iff_degree_lt hr).mpr ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr ?_)
    intro k hk
    unfold r
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (hP.trans_le hk),
      coeff_eq_zero_of_natDegree_lt (hQ.trans_le hk)]
    ring
  let F (i : Fin n) (z : ℝ) := heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)
  let G (i : Fin n) (z : ℝ) := heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*q.eval z)
  have hR (i : Fin n) :
      (fun z => heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*r.eval z)) =
        fun z => P*F i z-Q*G i z := by
    funext z
    simp only [r,F,G,eval_sub,eval_mul,eval_C]
    ring
  have hRi (i : Fin n) :
      Integrable (fun z => heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*r.eval z)) volume := by
    rw [hR]
    exact ((hPi i).const_mul P).sub ((hQi i).const_mul Q)
  have hRz (i : Fin n) :
      (∫ z, heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*r.eval z)) = 0 := by
    rw [hR]
    have hF : Integrable (F i) volume := hPi i
    have hG : Integrable (G i) volume := hQi i
    rw [integral_sub (hF.const_mul P) (hG.const_mul Q),integral_const_mul,integral_const_mul,
      show (∫ z, F i z) = 0 from hPz i,show (∫ z, G i z) = 0 from hQz i]
    ring
  have hpDeg := (heatHalflinePencil_nullPolynomial_roots ht hx hp hP s lam hPi hPz).2.1
  have hqDeg := (heatHalflinePencil_nullPolynomial_roots ht hx hq hQ s lam hQi hQz).2.1
  have hrDeg := (heatHalflinePencil_nullPolynomial_roots ht hx hr hDeg s lam hRi hRz).2.1
  have hP' : r.natDegree=p.natDegree := by omega
  have hQ' : r.natDegree=q.natDegree := by omega
  have hZero : r.leadingCoeff = 0 := by
    unfold leadingCoeff
    rw [show r.coeff r.natDegree = P*p.coeff r.natDegree-Q*q.coeff r.natDegree by
      simp only [r,coeff_sub,coeff_C_mul]]
    rw [← show P = q.coeff r.natDegree by rw [hQ']; rfl,
      ← show Q = p.coeff r.natDegree by rw [hP']; rfl]
    ring
  exact hr (leadingCoeff_eq_zero.mp hZero)

end
end AggarwalHuang
