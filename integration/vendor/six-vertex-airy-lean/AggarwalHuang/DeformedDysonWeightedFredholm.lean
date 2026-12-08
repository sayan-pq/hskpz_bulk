import AggarwalHuang.DeformedDysonRegionMoments

/-!
# The finite deformed Dyson Fredholm formula with a bounded measurable weight
-/

namespace AggarwalHuang

open Set MeasureTheory Matrix
open SixVertexJams.Dyson

noncomputable section

def dysonWeightedCorrelationIntegral {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ y : Fin k → ℝ, (Matrix.of (fun i j : Fin k => dysonDeformedKernel t x (y i) (y j))).det *
    ∏ i, g (y i)

/-- The Fredholm expansion computes the multiplicative functional of the actual finite
Dyson law. Bounded measurable step weights include joint generators on rank grids. -/
theorem integral_prod_one_add_dysonMotionMeasure_eq_weightedFredholm
    {n : ℕ} {t : ℝ} (ht : 0 < t) (x : strictChamber n)
    {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) :
    (∫ y, (∏ i, (1+g (y i))) ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      ∑' k : ℕ, dysonWeightedCorrelationIntegral t x.val g k/(k.factorial:ℝ) := by
  let A (i j : Fin n) (y : ℝ) := heatDensity t (y-x.val i)*dysonDualPolynomial t x.val j y
  let C := Matrix.of (fun i j : Fin n => ∫ y, A i j y*g y)
  have hI (i j : Fin n) : Integrable (fun y => A i j y*g y) volume := by
    simpa only [A,mul_assoc] using integrable_dyson_weight_pair ht x.val hg hB i j
  have hC (k : ℕ) : dysonWeightedCorrelationIntegral t x.val g k =
      ∑ f : Fin k → Fin n, (C.submatrix f f).det := by
    rw [dysonWeightedCorrelationIntegral,volume_pi]
    exact integral_dysonDeformedDet_mul_prod_eq_sum_submatrixDet x.val volume g hI
  have hB' (y : ℝ) : ‖1+g y‖ ≤ 1+B := (norm_add_le _ _).trans (by
    rw [norm_one]; exact add_le_add_left (hB y) _)
  rw [integral_prod_dysonMotionMeasure_deformed ht x (measurable_const.add hg) hB']
  have hEq : (Matrix.of fun i j : Fin n =>
      ∫ y, heatDensity t (y-x.val i)*(dysonDualPolynomial t x.val j y*(1+g y))) = 1+C := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply]
    have he (y : ℝ) : heatDensity t (y-x.val i)*(dysonDualPolynomial t x.val j y*(1+g y)) =
        A i j y + A i j y*g y := by simp only [A,mul_add,mul_one,mul_assoc]
    simp_rw [he]
    rw [integral_add (integrable_heatDensity_mul_dysonDual ht x.val i j) (hI i j)]
    rw [show (∫ y, A i j y) = (1 : Matrix (Fin n) (Fin n) ℝ) i j from
      dysonDeformed_biorthogonal ht x.property i j]
    rfl
  rw [hEq,show 1+C = 1+(1:ℝ) • C by rw [one_smul],det_one_add_smul_eq_tupleDeterminants,
    Fintype.card_fin,tsum_eq_sum (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro k _
    rw [hC,one_pow]
    ring
  · intro k hk
    rw [hC,sum_submatrixDet_eq_zero_of_rank_lt C (by rw [Finset.mem_range] at hk; omega),zero_div]

end
end AggarwalHuang
