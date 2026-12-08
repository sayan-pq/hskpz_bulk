import AggarwalHuang.DeformedDysonCountConcentration
import AggarwalHuang.DeformedDysonVarianceIntegral

/-!
# Deformed Dyson count variance bounded by either count mean

Real-rootedness of the actual count compression gives a diagonal
representative with spectrum in `[0,1]`.  The variance is the sum of
`p(1-p)` and is bounded by the expected count on either side.
-/

namespace AggarwalHuang

open Set Matrix Polynomial MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem trace_sub_trace_sq_bounds_of_real_spectrum {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hS : M.charpoly.Splits)
    (hR : ∀ a : ℝ, M.charpoly.IsRoot a → a ∈ Icc 0 1) :
    0 ≤ M.trace-(M*M).trace ∧
      M.trace-(M*M).trace ≤ min M.trace ((n:ℝ)-M.trace) := by
  obtain ⟨p,hP,hC⟩ := exists_realDiagonal_charpoly M hS
  have hTrace := trace_and_sq_eq_of_charpoly_eq hn hC
  have hMean : M.trace=∑ i, p i := by
    rw [hTrace.1]
    simp [Matrix.trace,Matrix.diag]
  have hSq : (M*M).trace=∑ i, (p i)^2 := by
    rw [hTrace.2,Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace,Matrix.diag,pow_two]
  have hVar : M.trace-(M*M).trace=∑ i, p i*(1-p i) := by
    rw [hMean,hSq,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hComp : (n:ℝ)-M.trace=∑ i : Fin n, (1-p i) := by
    rw [Finset.sum_sub_distrib,hMean]
    simp
  rw [hVar]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hR _ (hP i)).1
    (sub_nonneg.mpr (hR _ (hP i)).2)),le_min ?_ ?_⟩
  · rw [hMean]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (p i)]
  · rw [hComp]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (1-p i)]

theorem deformedDysonCountVariance_le_min_trace {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ) :
    deformedDysonCountVariance t x s ≤
      min (dysonCountCompression t x s).trace ((n:ℝ)-(dysonCountCompression t x s).trace) := by
  exact (trace_sub_trace_sq_bounds_of_real_spectrum hn (dysonCountCompression t x s)
    (dysonCountCompression_splits ht hx s) (fun a ha =>
      Ioo_subset_Icc_self (dysonCountCompression_real_root ht hx s a ha).1)).2

theorem variance_gueCountAbove_deformed_le_min_mean {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) (x : strictChamber n) (s : ℝ) :
    let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
    variance (fun y => (gueCountAbove s y:ℝ)) μ ≤
      min (∫ y, (gueCountAbove s y:ℝ) ∂μ) ((n:ℝ)-(∫ y, (gueCountAbove s y:ℝ) ∂μ)) := by
  intro μ
  have hMean : (∫ y, (gueCountAbove s y:ℝ) ∂μ)=(dysonCountCompression t x.val s).trace := by
    rw [integral_gueCountAbove_deformed (by omega) ht x s,
      ←dysonCountCompression_trace_eq_kernel ht]
  rw [variance_gueCountAbove_deformed_trace hn ht x s,hMean]
  exact deformedDysonCountVariance_le_min_trace hn ht x.property s

end
end AggarwalHuang
