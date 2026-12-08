import AggarwalHuang.DeformedDysonRankFromCounts
import AggarwalHuang.CrossThresholdKernelIntegral

/-!
# Absolutely convergent cross-threshold integrals for deformed Dyson motion
-/

namespace AggarwalHuang

open Set MeasureTheory Matrix
open SixVertexJams.Dyson

noncomputable section

/-- The product entering the count variance is absolutely integrable on
the full plane, including its diagonal. -/
theorem integrable_dysonDeformedKernel_reverseProduct {n : ℕ} {t : ℝ}
    (ht : 0<t) (x : Fin n → ℝ) :
    Integrable (fun p : ℝ×ℝ => dysonDeformedKernel t x p.1 p.2 *
      dysonDeformedKernel t x p.2 p.1) ((volume : Measure ℝ).prod volume) := by
  have hEq (p : ℝ×ℝ) : dysonDeformedKernel t x p.1 p.2 * dysonDeformedKernel t x p.2 p.1 =
      ∑ i : Fin n, ∑ j : Fin n,
        (heatDensity t (p.1-x j)*dysonDualPolynomial t x i p.1)*
          (heatDensity t (p.2-x i)*dysonDualPolynomial t x j p.2) := by
    simp only [dysonDeformedKernel_eq_dual_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hEq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_heatDensity_mul_dysonDual ht x j i).mul_prod
      (integrable_heatDensity_mul_dysonDual ht x i j)

/-- The actual count variance is a single absolutely convergent integral
over points on opposite sides of the counting threshold. -/
theorem deformedDysonCountVariance_eq_crossProductIntegral {n : ℕ} {t : ℝ}
    (ht : 0<t) {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ) :
    deformedDysonCountVariance t x s =
      ∫ p in Ioi s ×ˢ Iic s, dysonDeformedKernel t x p.1 p.2 *
        dysonDeformedKernel t x p.2 p.1 ∂((volume : Measure ℝ).prod volume) := by
  rw [setIntegral_prod _ (integrable_dysonDeformedKernel_reverseProduct ht x).restrict]
  exact trace_dysonCountCompression_defect_eq_crossKernel ht hx s

/-- A local inverse-square estimate and a bound on the remaining
cross-threshold region give a logarithmic variance estimate. -/
theorem deformedDysonCountVariance_le_of_crossProduct_bounds {n : ℕ} {t : ℝ}
    (ht : 0<t) {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ)
    (A : Set (ℝ×ℝ)) (hA : MeasurableSet A) (hAQ : A⊆Ioi s ×ˢ Iic s)
    {L T : ℝ}
    (hLocal : (∫ p in A, dysonDeformedKernel t x p.1 p.2 * dysonDeformedKernel t x p.2 p.1
      ∂((volume : Measure ℝ).prod volume))≤L)
    (hTail : (∫ p in (Ioi s ×ˢ Iic s)\A,
      dysonDeformedKernel t x p.1 p.2 * dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume))≤T) :
    deformedDysonCountVariance t x s≤L+T := by
  let K (p : ℝ×ℝ) := dysonDeformedKernel t x p.1 p.2 * dysonDeformedKernel t x p.2 p.1
  have hI := integrable_dysonDeformedKernel_reverseProduct ht x
  rw [deformedDysonCountVariance_eq_crossProductIntegral ht hx s]
  have hSplit := setIntegral_union (μ:=(volume : Measure ℝ).prod volume)
    (f:=K) (s:=A) (t:=(Ioi s ×ˢ Iic s)\A)
    disjoint_sdiff_right ((measurableSet_Ioi.prod measurableSet_Iic).diff hA)
    (hI.integrableOn) (hI.integrableOn)
  have hUnion : A∪((Ioi s ×ˢ Iic s)\A)=Ioi s ×ˢ Iic s := union_diff_cancel hAQ
  rw [hUnion] at hSplit
  rw [hSplit]
  exact add_le_add hLocal hTail

end
end AggarwalHuang
