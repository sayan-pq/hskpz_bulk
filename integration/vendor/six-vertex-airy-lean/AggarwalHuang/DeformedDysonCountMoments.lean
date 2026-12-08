import AggarwalHuang.DeformedDysonCountIntegrals
import AggarwalHuang.DeformedDysonRegionMoments
import Mathlib.Probability.Moments.Basic

/-!
# Exact factorial moments of the deformed Dyson half-line count
-/

namespace AggarwalHuang

open Matrix Set MeasureTheory Polynomial ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

private theorem integrable_choose_gueCountAbove {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] (s : ℝ) (k : ℕ) :
    Integrable (fun y => ((gueCountAbove s y).choose k : ℝ)) μ := by
  simpa only [dysonCountIn_Ioi] using integrable_choose_dysonCountIn μ (measurableSet_Ioi (a := s)) k

/-- The expected binomial coefficient of a half-line count is the
corresponding coefficient of its finite determinant. -/
theorem integral_choose_gueCountAbove_deformed {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s : ℝ) {k : ℕ} (hk : k ≤ n) :
    let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
    let C := dysonCountCompression t x.val s
    (∫ y, ((gueCountAbove s y).choose k : ℝ) ∂μ) =
      (∑ f : Fin k → Fin n, (C.submatrix f f).det) / (k.factorial : ℝ) := by
  clear hk
  have h := integral_choose_dysonCountIn_deformed ht x (measurableSet_Ioi (a := s)) k
  rw [dysonRegionCorrelationIntegral,integral_dysonDeformedRegionDet_eq_sum_submatrixDet ht x.val (Ioi s)] at h
  simpa only [dysonCountIn_Ioi, dysonCountCompression, dysonRegionCompression] using h

theorem sum_submatrixDet_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ f : Fin 1 → Fin n, (M.submatrix f f).det) = M.trace := by
  simpa only [Matrix.det_fin_one,Matrix.submatrix_apply, Matrix.trace, Matrix.diag, Equiv.funUnique_apply, show (default : Fin 1) = 0 from rfl] using
    (Equiv.funUnique (Fin 1) (Fin n)).sum_comp (fun i => M i i)

theorem sum_submatrixDet_two {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ f : Fin 2 → Fin n, (M.submatrix f f).det) = M.trace^2-(M*M).trace := by
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n := finTwoArrowEquiv (Fin n)
  have h := e.sum_comp (fun z : Fin n × Fin n => M z.1 z.1*M z.2 z.2-M z.1 z.2*M z.2 z.1)
  change (∑ f : Fin 2 → Fin n, (M (f 0) (f 0)*M (f 1) (f 1)-M (f 0) (f 1)*M (f 1) (f 0))) = _ at h
  have h1 : (∑ z : Fin n × Fin n, M z.1 z.1*M z.2 z.2) = M.trace^2 := by
    rw [Fintype.sum_prod_type,Matrix.trace,pow_two,Finset.sum_mul]
    simp only [Matrix.diag,Finset.mul_sum]
  have h2 : (∑ z : Fin n × Fin n, M z.1 z.2*M z.2 z.1) = (M*M).trace := by
    simp only [Fintype.sum_prod_type,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  simpa only [Matrix.det_fin_two,Matrix.submatrix_apply,Finset.sum_sub_distrib,h1,h2] using h

/-- The mean is the integrated diagonal of the deformed kernel. -/
theorem integral_gueCountAbove_deformed {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s : ℝ) :
    (∫ y, (gueCountAbove s y : ℝ) ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      ∫ y in Ioi s, dysonDeformedKernel t x.val y y := by
  rw [← dysonCountCompression_trace_eq_kernel ht]
  simpa only [Nat.choose_one_right,sum_submatrixDet_one,Nat.factorial_one,Nat.cast_one,div_one] using
    integral_choose_gueCountAbove_deformed ht x s hn

set_option maxHeartbeats 1600000 in
/-- The variance is the trace of the deformed half-line compression times
its complement, without a self-adjointness or spectral hypothesis. -/
theorem variance_gueCountAbove_deformed_trace {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s : ℝ) :
    let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
    let M := dysonCountCompression t x.val s
    variance (fun y => (gueCountAbove s y : ℝ)) μ = M.trace-(M*M).trace := by
  intro μ M
  let N (y : Fin n → ℝ) := (gueCountAbove s y : ℝ)
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hN : Measurable N :=
    (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp (measurable_gueCountAbove s)
  have hLp : MemLp N 2 μ := memLp_of_bounded (a := 0) (b := n)
    (ae_of_all _ fun y => ⟨Nat.cast_nonneg _,by
      exact_mod_cast (show gueCountAbove s y ≤ n by simpa using gueCountAbove_le_card s y)⟩)
    hN.aestronglyMeasurable 2
  have hMean : (∫ y, N y ∂μ) = M.trace := by
    rw [show M.trace = ∫ y in Ioi s, dysonDeformedKernel t x.val y y from
      dysonCountCompression_trace_eq_kernel ht x.val s]
    exact integral_gueCountAbove_deformed (by omega) ht x s
  have hFact : (∫ y, ((gueCountAbove s y).choose 2 : ℝ) ∂μ) =
      (M.trace^2-(M*M).trace)/2 := by
    have h := integral_choose_gueCountAbove_deformed (k := 2) ht x s hn
    change (∫ y, ((gueCountAbove s y).choose 2 : ℝ) ∂μ) =
      (∑ f : Fin 2 → Fin n, (M.submatrix f f).det) / ((2:ℕ).factorial : ℝ) at h
    simpa only [sum_submatrixDet_two, Nat.factorial_two, Nat.cast_ofNat] using h
  have hSq : (∫ y, N y^2 ∂μ) = M.trace+(M.trace^2-(M*M).trace) := by
    have hEq (y : Fin n → ℝ) : N y^2 = N y+2*((gueCountAbove s y).choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      unfold N
      ring
    simp_rw [hEq]
    rw [integral_add (hLp.integrable (by norm_num)) ((integrable_choose_gueCountAbove μ s 2).const_mul _),
      integral_const_mul,hMean,hFact]
    ring
  rw [variance_eq_sub hLp]
  change (∫ y, N y^2 ∂μ) - (∫ y, N y ∂μ)^2 = _
  rw [hSq,hMean]
  ring

/-- The variance equals the exact signed cross-half-line kernel integral. -/
theorem variance_gueCountAbove_deformed {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s : ℝ) :
    variance (fun y => (gueCountAbove s y : ℝ)) (dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      ∫ y in Ioi s, (∫ z in Iic s,
        dysonDeformedKernel t x.val y z * dysonDeformedKernel t x.val z y) := by
  rw [variance_gueCountAbove_deformed_trace hn ht]
  exact trace_dysonCountCompression_defect_eq_crossKernel ht x.property s

end
end AggarwalHuang
