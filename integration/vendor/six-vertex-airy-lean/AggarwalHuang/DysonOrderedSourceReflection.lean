import AggarwalHuang.DysonNegConjugatePhase
import AggarwalHuang.DysonGraphCountSourceReflection
import AggarwalHuang.SmallSupportDysonLeftEdge

/-! # Source reflection with the increasing particle labels retained -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dysonStartingPolynomial_comp_equiv {n : ℕ} (x : Fin n → ℝ)
    (e : Fin n ≃ Fin n) :
    dysonStartingPolynomial (fun i => x (e i))=dysonStartingPolynomial x := by
  unfold dysonStartingPolynomial Lagrange.nodal
  exact Equiv.prod_comp e (fun i => Polynomial.X-Polynomial.C (x i:ℂ))

theorem finiteDysonPhase_comp_equiv {n : ℕ} (x : Fin n → ℝ)
    (e : Fin n ≃ Fin n) (t E : ℝ) (z : ℂ) :
    finiteDysonPhase t E (fun i => x (e i)) z=finiteDysonPhase t E x z := by
  unfold finiteDysonPhase
  congr 1
  exact Equiv.sum_comp e (fun i => Complex.log (z-(x i:ℂ)))

theorem dysonGraphCountIntegrand_comp_equiv {n : ℕ} (x : Fin n → ℝ)
    (e : Fin n ≃ Fin n) (t E : ℝ) (G : VerticalGraph) (z : ℂ) :
    dysonGraphCountIntegrand (fun i => x (e i)) t E G z=dysonGraphCountIntegrand x t E G z := by
  simp only [dysonGraphCountIntegrand,dysonStartingPolynomial_comp_equiv]

theorem dysonStartingPolynomial_reflect_eq_neg {n : ℕ} (x : Fin n → ℝ) :
    dysonStartingPolynomial (reflectDysonSource x)=dysonStartingPolynomial (fun i => -x i) := by
  exact dysonStartingPolynomial_comp_equiv (fun i => -x i) Fin.revPerm

theorem finiteDysonPhase_reflectDysonSource_neg_conj {n : ℕ} (x : Fin n → ℝ)
    (t E : ℝ) {z : ℂ} (hz : 0 < z.im) :
    finiteDysonPhase t (-E) (reflectDysonSource x) (-conj z)=
      conj (finiteDysonPhase t E x z)+(n:ℂ)*(Real.pi:ℂ)*I := by
  have h := finiteDysonPhase_comp_equiv (fun i => -x i) Fin.revPerm t (-E) (-conj z)
  change finiteDysonPhase t (-E) (reflectDysonSource x) (-conj z)=_ at h
  rw [h]
  exact finiteDysonPhase_neg_conj_source x t E hz

theorem gaussianInverseHeatIntegrand_reflectDysonSource_neg_conj {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (z : ℂ) :
    gaussianInverseHeatIntegrand (dysonStartingPolynomial (reflectDysonSource x)) t (-E) (-conj z)=
      (-1:ℂ)^n*conj (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z) := by
  rw [dysonStartingPolynomial_reflect_eq_neg]
  exact gaussianInverseHeatIntegrand_neg_conj_source x t E z

theorem dysonGraphCountIntegrand_reflectDysonSource_neg_conj {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph)
    {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    {z : ℂ} (hz : (G.path z.im).re ≠ z.re) :
    dysonGraphCountIntegrand (reflectDysonSource x) t (-E) G.negConj (-conj z)=
      -conj (dysonGraphCountIntegrand x t E G z) := by
  have h := dysonGraphCountIntegrand_comp_equiv (fun i => -x i) Fin.revPerm t (-E) G.negConj (-conj z)
  change dysonGraphCountIntegrand (reflectDysonSource x) t (-E) G.negConj (-conj z)=_ at h
  rw [h]
  exact dysonGraphCountIntegrand_neg_conj_source x ht E G hB hVel hM hz

end
end AggarwalHuang
