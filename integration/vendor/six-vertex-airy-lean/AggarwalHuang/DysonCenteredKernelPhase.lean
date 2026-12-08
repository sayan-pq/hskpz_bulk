import AggarwalHuang.DysonDeformedArcKernel
import AggarwalHuang.DysonSaddlePhaseLimit

/-!
# The centered phase of the deformed kernel
-/

namespace AggarwalHuang

open Complex Matrix Polynomial
open scoped BigOperators

noncomputable section

theorem exp_finiteDysonPhase_eq {n : ℕ} (x : Fin n → ℝ) (t y : ℝ) (w : ℂ)
    (hw : ∀ i, w ≠ (x i:ℂ)) :
    Complex.exp (finiteDysonPhase t y x w) =
      Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ))*(dysonStartingPolynomial x).eval w := by
  simp only [finiteDysonPhase,Complex.exp_add,Complex.exp_sum,dysonStartingPolynomial,
    Lagrange.eval_nodal,Complex.exp_log (sub_ne_zero.mpr (hw _))]

theorem dysonHeatContour_integrand_eq_phase {n : ℕ} (x : Fin n → ℝ) (t y z : ℝ)
    {w v : ℂ} (hw : ∀ i, w ≠ (x i:ℂ)) (hv : ∀ i, v ≠ (x i:ℂ)) (hWV : w ≠ v) :
    (complexHeatDensity t ((z:ℂ)-v)*(dysonStartingPolynomial x).eval w /
      ((w-v)*(dysonStartingPolynomial x).eval v)) *
      Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ)) =
      ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) •
        (Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t z x v)/(w-v)) := by
  have hP : (dysonStartingPolynomial x).eval v ≠ 0 := by
    unfold dysonStartingPolynomial
    exact Lagrange.eval_nodal_not_at_node fun i _ => hv i
  have hNeg : -((z:ℂ)-v)^2/(2*(t:ℂ)) = -((v-(z:ℂ))^2/((2*t:ℝ):ℂ)) := by
    push_cast
    ring
  rw [Complex.exp_sub,exp_finiteDysonPhase_eq x t y w hw,exp_finiteDysonPhase_eq x t z v hv,
    complexHeatDensity,hNeg,Complex.exp_neg,Complex.real_smul]
  field_simp [(sub_ne_zero.mpr hWV),hP,Complex.exp_ne_zero]

theorem dysonCenteredPhase_exp_gauge {n : ℕ} (x : Fin n → ℝ) (t y z a : ℝ)
    (w v : ℂ) :
    Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t z x v) =
      Complex.exp (finiteDysonPhase t y x a) *
        Complex.exp ((finiteDysonPhase t y x w-finiteDysonPhase t y x a)-
          (finiteDysonPhase t z x v-finiteDysonPhase t z x a)) *
        (Complex.exp (finiteDysonPhase t z x a))⁻¹ := by
  rw [← Complex.exp_neg,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

/-- A ratio of one-point gauge factors preserves every determinant. -/
theorem det_dysonKernel_gauge {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)
    (hc : ∀ i, c i ≠ 0) :
    Matrix.det (fun i j => c i*K i j*(c j)⁻¹) = Matrix.det K := by
  have h : (fun i j => c i*K i j*(c j)⁻¹) =
      Matrix.diagonal c * K * Matrix.diagonal (fun i => (c i)⁻¹) := by
    ext i j
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [mul_comm (∏ i, c i) _,mul_assoc,← Finset.prod_mul_distrib]
  simp [hc]

theorem criticalDysonScale_eq_squareRootDysonReciprocalMoment {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hEdge : squareRootDysonReciprocalMoment a 2 = t⁻¹) :
    criticalDysonScale t = (t^3*squareRootDysonReciprocalMoment a 3)^(-(1/3:ℝ)) := by
  have hM (k : ℕ) : squareRootDysonReciprocalMoment a k =
      dysonSquareRootPrefactor*squareRootEdgeIntegral dysonSquareRootCutoff a k :=
    squareRootEdgeMeasure_reciprocalMoment a k
  rw [hM 2] at hEdge
  rw [criticalDysonScale_eq ht ha hEdge,dysonSquareRootScale,hM 3,mul_assoc]

end

end AggarwalHuang
