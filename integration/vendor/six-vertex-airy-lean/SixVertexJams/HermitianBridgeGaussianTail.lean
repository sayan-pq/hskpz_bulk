import SixVertexJams.HermitianBrownianBridge
import SixVertexJams.BrownianBridgeGaussianTail

/-!
# Gaussian tails for the Hermitian bridge eigenpaths
-/

namespace SixVertexJams.Dyson

open Matrix Set MeasureTheory Brownian Finset
open scoped Topology ENNReal BigOperators ComplexConjugate

noncomputable section

private theorem trace_hermitian_mul_self {n : ℕ} (A : HermitianMatrix (Fin n)) :
    (A.val * A.val).trace.re = ∑ i, ∑ j, ‖A.val i j‖ ^ 2 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : conj (A.val i j) = A.val j i := Matrix.IsHermitian.ext_iff.mp A.property j i
  rw [← h, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem norm_hermitianBridgeEigenPath_le {n : ℕ} (f : HermitianBridgeDrivers n)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ k, ‖f k‖ ≤ M) :
    ‖hermitianBridgeEigenPath f‖ ≤ 2 * (n : ℝ) * M := by
  have hB : 0 ≤ 2 * (n : ℝ) * M := by positivity
  apply (ContinuousMap.norm_le _ hB).mpr
  intro t
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  change ‖sortedEigenvalues (hermitianBridgeAt f t) i‖ ≤ _
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hB, sq_abs]
  refine (sq_sortedEigenvalues_le_trace_mul_self _ i).trans ?_
  rw [trace_hermitian_mul_self]
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (2 * M) ^ 2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hermitianBridgeAt_entry_norm_le f hM h t i j) _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The ordered eigenpaths of the pinned Hermitian bridge have Gaussian sup-norm tails. -/
theorem exists_hermitianBridgeEigenMeasure_gaussianTail (n : ℕ) :
    ∃ C > 0, ∃ c > 0, ∀ R ≥ 0, hermitianBridgeEigenMeasure n
      {p | R < ‖p‖} ≤ ENNReal.ofReal (C * Real.exp (-c * R ^ 2)) := by
  obtain ⟨C₀, hC₀, c₀, hc₀, hTail⟩ := exists_brownianUnitBridgeMeasure_gaussianTail
  let K := 2 * ((n : ℝ) + 1)
  have hK : 0 < K := by unfold K; positivity
  let I := Bool × Fin n × Fin n
  let C := ((Fintype.card I : ℝ) + 1) * C₀
  refine ⟨C, by unfold C; positivity, c₀ / K ^ 2, by positivity, ?_⟩
  intro R hR
  let r := R / K
  have hr : 0 ≤ r := div_nonneg hR hK.le
  let A : Set (HermitianEigenPath n) := {p | R < ‖p‖}
  let E (k : I) : Set (HermitianBridgeDrivers n) := {f | r < ‖f k‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_norm.measurable
  change hermitianBridgeEigenMeasure n A ≤ _
  rw [hermitianBridgeEigenMeasure, Measure.map_apply continuous_hermitianBridgeEigenPath.measurable hA]
  have hSub : hermitianBridgeEigenPath ⁻¹' A ⊆ ⋃ k, E k := by
    intro f hf
    change R < ‖hermitianBridgeEigenPath f‖ at hf
    by_contra! h
    have hf' (k : I) : ‖f k‖ ≤ r := le_of_not_gt (fun hk => h (Set.mem_iUnion.mpr ⟨k, hk⟩))
    have hB := norm_hermitianBridgeEigenPath_le f hr hf'
    have hM : 2 * (n : ℝ) * r ≤ R := by
      have he : K * r = R := by unfold r; field_simp [hK.ne']
      rw [← he]
      apply mul_le_mul_of_nonneg_right _ hr
      unfold K
      linarith
    exact hf.not_ge (hB.trans hM)
  have hEach (k : I) : hermitianBridgeDriverMeasure n (E k) ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀ * r ^ 2)) := by
    have hK := measurePreserving_eval (fun _ : I => brownianUnitBridgeMeasure) k
    have hM : MeasurableSet {p : UnitPath | r < ‖p‖} := measurableSet_lt measurable_const continuous_norm.measurable
    have hEq : hermitianBridgeDriverMeasure n (E k) = brownianUnitBridgeMeasure {p : UnitPath | r < ‖p‖} := by
      change (Measure.pi (fun _ : I => brownianUnitBridgeMeasure)) ((Function.eval k) ⁻¹' {p : UnitPath | r < ‖p‖}) = _
      rw [← Measure.map_apply hK.measurable hM, hK.map_eq]
    rw [hEq]
    exact hTail r hr
  calc
    _ ≤ hermitianBridgeDriverMeasure n (⋃ k, E k) := measure_mono hSub
    _ ≤ ∑ k, hermitianBridgeDriverMeasure n (E k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : I, ENNReal.ofReal (C₀ * Real.exp (-c₀ * r ^ 2)) := Finset.sum_le_sum fun k _ => hEach k
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have he : -c₀ * r ^ 2 = -(c₀ / K ^ 2) * R ^ 2 := by unfold r; ring
      rw [he, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hC₀.le) (Real.exp_nonneg _)

end

end SixVertexJams.Dyson
