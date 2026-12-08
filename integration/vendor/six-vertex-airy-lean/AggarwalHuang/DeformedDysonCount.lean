import AggarwalHuang.DeformedDysonWeightedCount

/-!
# The half-line count determinant for finite deformed Dyson motion
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory
open SixVertexJams.Dyson

noncomputable section

/-- The half-line compression in the biorthogonal heat and dual basis. -/
def dysonCountCompression {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ y in Ioi s, heatDensity t (y-x i)*dysonDualPolynomial t x j y

/-- The exponential moment of the deformed Dyson half-line count. -/
theorem integral_exp_gueCountAbove_deformed {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s θ : ℝ) :
    (∫ y, Real.exp (θ*(gueCountAbove s y : ℝ))
      ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      (1+(Real.exp θ-1) • dysonCountCompression t x.val s).det := by
  have h := integral_pow_dysonCountIn_deformed ht x (measurableSet_Ioi (a := s)) (Real.exp θ-1)
  have he : 1+(Real.exp θ-1) = Real.exp θ := by ring
  simp only [he,dysonCountIn_Ioi,← Real.exp_nat_mul] at h
  simpa only [mul_comm (θ:ℝ),show dysonRegionCompression t x.val (Ioi s) =
    dysonCountCompression t x.val s from rfl] using h

end
end AggarwalHuang
