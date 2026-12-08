import AggarwalHuang.DeformedDysonCount

/-!
# Trace identities for the deformed half-line compression
-/

namespace AggarwalHuang

open Set MeasureTheory Matrix
open SixVertexJams.Dyson

noncomputable section

theorem dysonCountCompression_trace_eq_kernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (s : ℝ) :
    (dysonCountCompression t x s).trace = ∫ y in Ioi s, dysonDeformedKernel t x y y := by
  simp only [Matrix.trace,dysonDeformedKernel_eq_dual_sum]
  rw [integral_finsetSum _ (fun j _ => (integrable_heatDensity_mul_dysonDual ht x j j).mul_const
    (1:ℝ) |>.congr (ae_of_all _ fun y => by simp [mul_comm]) |>.restrict)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.diag_apply,dysonCountCompression,Matrix.of_apply,mul_comm]

theorem one_sub_dysonCountCompression_apply {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ) (i j : Fin n) :
    (1-dysonCountCompression t x s) i j =
      ∫ y in Iic s, heatDensity t (y-x i)*dysonDualPolynomial t x j y := by
  simp only [Matrix.sub_apply]
  apply sub_eq_of_eq_add
  have h := integral_add_compl (measurableSet_Ioi (a := s)) (integrable_heatDensity_mul_dysonDual ht x i j)
  rw [compl_Ioi,dysonDeformed_biorthogonal ht hx] at h
  simpa only [dysonCountCompression,Matrix.of_apply,add_comm] using h.symm

/-- The cross-half-line product is the trace defect that governs the
variance of the deformed determinant. -/
theorem trace_dysonCountCompression_defect_eq_crossKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ) :
    let C := dysonCountCompression t x s
    C.trace-(C*C).trace =
      ∫ y in Ioi s, (∫ z in Iic s,
        dysonDeformedKernel t x y z * dysonDeformedKernel t x z y) := by
  intro C
  let D := 1-C
  have hT : C.trace-(C*C).trace = (C*D).trace := by
    unfold D
    rw [mul_sub,mul_one,Matrix.trace_sub]
  rw [hT,Matrix.trace]
  let H (i : Fin n) (y : ℝ) := heatDensity t (y-x i)
  let P (i : Fin n) (y : ℝ) := dysonDualPolynomial t x i y
  have hInt (i j : Fin n) : Integrable (fun y => H i y*P j y) volume :=
    integrable_heatDensity_mul_dysonDual ht x i j
  have hF (y : ℝ) :
      (∫ z in Iic s, dysonDeformedKernel t x y z * dysonDeformedKernel t x z y) =
        ∑ i : Fin n, ∑ j : Fin n, (H i y*P j y)*D j i := by
    have he (z : ℝ) : dysonDeformedKernel t x y z * dysonDeformedKernel t x z y =
        ∑ i : Fin n, ∑ j : Fin n, (H i y*P j y)*(H j z*P i z) := by
      simp only [dysonDeformedKernel_eq_dual_sum,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold H P
      ring
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ((hInt j i).const_mul _).restrict)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => ((hInt j i).const_mul _).restrict)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    congr 1
    exact (one_sub_dysonCountCompression_apply ht hx s j i).symm
  simp_rw [hF]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ((hInt i j).mul_const _).restrict)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => ((hInt i j).mul_const _).restrict)]
  change (C*D) i i = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const]
  rfl

end
end AggarwalHuang
