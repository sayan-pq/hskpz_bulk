import AggarwalHuang.BridgeDyadicModulus
import AggarwalHuang.HermitianEigenvaluePerturbation
import AggarwalHuang.HermitianUniformRigidity
import SixVertexJams.HermitianUnitaryCoordinates

/-!
# A spectral modulus for the Hermitian Brownian bridge
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Matrix
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology Matrix.Norms.L2Operator

noncomputable section

theorem hermitianOfCoordinates_opNorm_le {n : ℕ} (z : HermitianCoordinate n → ℝ) :
    ‖(hermitianOfCoordinates z).val‖ ≤ Real.sqrt (∑ i, z i^2) := by
  let A := hermitianOfCoordinates z
  have hSum : 0 ≤ ∑ i, z i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  apply hermitian_opNorm_le_of_eigenvalues A (Real.sqrt_nonneg _)
  intro j
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt hSum]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have h := sq_sortedEigenvalues_le_trace_mul_self A (e.symm j)
  change (sortedEigenvalues A (e.symm j))^2 ≤ (A.val*A.val).trace.re at h
  have he : A.property.eigenvalues j = sortedEigenvalues A (e.symm j) := rfl
  rw [he,← trace_sq_hermitianOfCoordinates z]
  simpa only [pow_two] using h

private theorem hermitianBridgeAt_sub_eq {n : ℕ} (f : HermitianBridgeDrivers n) (s t : UnitTime) :
    (hermitianBridgeAt f t).val - (hermitianBridgeAt f s).val =
      (hermitianOfCoordinates (hermitianBridgeCoordinateAt f t-hermitianBridgeCoordinateAt f s)).val := by
  rw [hermitianBridgeAt_eq_hermitianOfCoordinates,hermitianBridgeAt_eq_hermitianOfCoordinates]
  apply sub_eq_of_eq_add
  rw [← hermitianOfCoordinates_add,sub_add_cancel]

/-- The scalar dyadic estimates control the whole Hermitian matrix in operator norm. -/
theorem hermitianBridgeDriverMeasure_matrix_modulus {n : ℕ} {Q : ℝ} (hQ : 5 ≤ Q) :
    let D := Fintype.card (HermitianCoordinate n)
    hermitianBridgeDriverMeasure n {f | ∃ s t : UnitTime,
      (18*Q*Real.sqrt (D:ℝ)) * |(t:ℝ)-(s:ℝ)|^(1/3:ℝ) <
        ‖(hermitianBridgeAt f t).val-(hermitianBridgeAt f s).val‖} ≤
      ENNReal.ofReal ((D:ℝ)*8*Real.exp (-Q^2/2)) := by
  intro D
  let B : Set UnitPath := {p | ∃ s t : UnitTime,
    18*Q * |(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|}
  let X (j : HermitianCoordinate n) (f : HermitianBridgeDrivers n) := hermitianBridgeCoordinatePaths f j
  let E (j : HermitianCoordinate n) := X j ⁻¹' B
  have hO : IsOpen B := by
    have hUnion : B = ⋃ s : UnitTime, ⋃ t : UnitTime, {p : UnitPath |
      18*Q * |(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|} := by
      ext p
      simp only [B,mem_setOf_eq,mem_iUnion]
    rw [hUnion]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt continuous_const (by fun_prop)
  have hMass (j : HermitianCoordinate n) :
      hermitianBridgeDriverMeasure n (E j) ≤ ENNReal.ofReal (8*Real.exp (-Q^2/2)) := by
    have hX : Measurable (X j) := ((continuous_apply j).comp continuous_hermitianBridgeCoordinatePaths).measurable
    have h : (hermitianBridgeDriverMeasure n).map (X j) = brownianUnitBridgeMeasure := by
      change (hermitianBridgeDriverMeasure n).map ((fun p : HermitianCoordinate n → UnitPath => p j) ∘
        hermitianBridgeCoordinatePaths) = _
      rw [← Measure.map_map (measurable_pi_apply j) continuous_hermitianBridgeCoordinatePaths.measurable,
        hermitianBridgeCoordinatePaths_law]
      exact (measurePreserving_eval (fun _ : HermitianCoordinate n => brownianUnitBridgeMeasure) j).map_eq
    rw [show E j = X j ⁻¹' B from rfl,← Measure.map_apply hX hO.measurableSet,h]
    exact brownianUnitBridgeMeasure_holder_oneThird_tail hQ
  have hSub : {f : HermitianBridgeDrivers n | ∃ s t : UnitTime,
      (18*Q*Real.sqrt (D:ℝ)) * |(t:ℝ)-(s:ℝ)|^(1/3:ℝ) <
        ‖(hermitianBridgeAt f t).val-(hermitianBridgeAt f s).val‖} ⊆ ⋃ j, E j := by
    rintro f ⟨s,t,hBig⟩
    by_contra! hE
    let d := 18*Q * |(t:ℝ)-(s:ℝ)|^(1/3:ℝ)
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    let z := hermitianBridgeCoordinateAt f t-hermitianBridgeCoordinateAt f s
    have hδ (j : HermitianCoordinate n) : |z j| ≤ d := by
      by_contra! h
      exact hE (mem_iUnion.mpr ⟨j,s,t,h⟩)
    have hSum : (∑ j, z j^2) ≤ (D:ℝ)*d^2 := by
      calc
        _ ≤ ∑ _ : HermitianCoordinate n, d^2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) hd).mpr (hδ j)
        _ = _ := by simp [D,nsmul_eq_mul]
    have hN : ‖(hermitianBridgeAt f t).val-(hermitianBridgeAt f s).val‖ ≤
        Real.sqrt (D:ℝ)*d := by
      rw [hermitianBridgeAt_sub_eq]
      refine (hermitianOfCoordinates_opNorm_le z).trans ((Real.sqrt_le_sqrt hSum).trans_eq ?_)
      rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hd]
    have hh : Real.sqrt (D:ℝ)*d = (18*Q*Real.sqrt (D:ℝ)) * |(t:ℝ)-(s:ℝ)|^(1/3:ℝ) := by
      dsimp only [d]
      ring
    exact (not_lt_of_ge (hN.trans_eq hh)) hBig
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum
    fun i _ => hMass i).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  dsimp [D]
  ring

/-- Every ordered eigenvalue inherits the Hermitian path modulus. -/
theorem hermitianBridgeEigenMeasure_modulus_bound {n : ℕ} (i : Fin (Fintype.card (Fin n)))
    {Q : ℝ} (hQ : 5 ≤ Q) :
    let D := Fintype.card (HermitianCoordinate n)
    hermitianBridgeEigenMeasure n (hermitianEigenModulusFailure i (18*Q*Real.sqrt (D:ℝ))) ≤
      ENNReal.ofReal ((D:ℝ)*8*Real.exp (-Q^2/2)) := by
  intro D
  let E := hermitianEigenModulusFailure i (18*Q*Real.sqrt (D:ℝ))
  have hE : MeasurableSet E := by
    apply IsOpen.measurableSet
    have hUnion : E = ⋃ s : UnitTime, ⋃ t : UnitTime, {p : HermitianEigenPath n |
        (18*Q*Real.sqrt (D:ℝ)) * |(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t i-p s i|} := by
      ext p
      simp only [E,hermitianEigenModulusFailure,mem_setOf_eq,mem_iUnion]
    rw [hUnion]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt continuous_const (by fun_prop)
  change hermitianBridgeEigenMeasure n E ≤ _
  rw [hermitianBridgeEigenMeasure,Measure.map_apply continuous_hermitianBridgeEigenPath.measurable hE]
  refine (measure_mono ?_).trans (hermitianBridgeDriverMeasure_matrix_modulus hQ)
  rintro p ⟨s,t,h⟩
  exact ⟨s,t,h.trans_le (sortedEigenvalues_abs_sub_le_opNorm _ _ i)⟩

/-- A fixed-time GUE estimate yields a uniform ordered-eigenvalue estimate on the bridge. -/
theorem hermitianBridge_uniform_location_tail_of_GUE {n T : ℕ} (hT : 0 < T)
    (i : Fin (Fintype.card (Fin n))) (γ : ℝ) {ε Q : ℝ} (hε : 0 ≤ ε) (hQ : 5 ≤ Q)
    {q : ℝ≥0∞}
    (hGUE : standardGaussianCoordinates (HermitianCoordinate n)
      {z | 2*ε < |sortedEigenvalues (hermitianOfCoordinates z) i-γ|} ≤ q) :
    let D := Fintype.card (HermitianCoordinate n)
    hermitianBridgeEigenMeasure n
      {p | ∃ t : UnitTime, ε + 18*Q*Real.sqrt (D:ℝ)*((T:ℝ)⁻¹)^(1/3:ℝ) +
        |γ| * Real.sqrt ((T:ℝ)⁻¹) < |p t i-bridgeSnapshotScale t*γ|} ≤
      ENNReal.ofReal ((D:ℝ)*8*Real.exp (-Q^2/2)) + (T+1 : ℕ)*q := by
  intro D
  have hB : 0 ≤ 18*Q*Real.sqrt (D:ℝ) := by positivity
  exact (hermitianBridge_uniform_location_tail hT i γ hε hB hGUE).trans
    (add_le_add_left (hermitianBridgeEigenMeasure_modulus_bound i hQ) _)

end
end AggarwalHuang
