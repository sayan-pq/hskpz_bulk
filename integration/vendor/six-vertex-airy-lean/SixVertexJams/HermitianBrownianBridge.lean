import AHPortCompat
import SixVertexJams.HermitianEigenvalueContinuity
import SixVertexJams.BrownianBridge
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The pinned Hermitian Brownian matrix bridge

The diagonal entries are independent real unit bridges. Each upper
off-diagonal entry has independent real and imaginary bridges scaled by
`1/sqrt 2`, and the lower entries are their conjugates.
-/

namespace SixVertexJams.Dyson

open Matrix MeasureTheory ProbabilityTheory Filter Set Brownian
open scoped Topology ComplexConjugate

noncomputable section

abbrev HermitianBridgeDrivers (n : ℕ) := (Bool × Fin n × Fin n) → UnitPath

def hermitianBridgeDriverMeasure (n : ℕ) : Measure (HermitianBridgeDrivers n) :=
  Measure.pi (fun _ : Bool × Fin n × Fin n => brownianUnitBridgeMeasure)

instance (n : ℕ) : IsProbabilityMeasure (hermitianBridgeDriverMeasure n) := by
  unfold hermitianBridgeDriverMeasure
  infer_instance

private def upperEntry {n : ℕ} (f : HermitianBridgeDrivers n) (t : UnitTime)
    (i j : Fin n) : ℂ :=
  (f (false, i, j) t + Complex.I * (f (true, i, j) t : ℂ)) / (Real.sqrt 2 : ℝ)

/-- Hermitian matrix at one time of the pinned matrix bridge. -/
def hermitianBridgeAt {n : ℕ} (f : HermitianBridgeDrivers n) (t : UnitTime) : HermitianMatrix (Fin n) :=
  ⟨fun i j => if i < j then upperEntry f t i j else
      if j < i then conj (upperEntry f t j i) else (f (false, i, i) t : ℂ), by
    apply IsHermitian.ext_iff.mpr
    intro i j
    rcases lt_trichotomy i j with hi | he | hj
    · simp [hi, not_lt.mpr hi.le]
    · subst j
      simp
    · simp [hj, not_lt.mpr hj.le]⟩

theorem continuous_hermitianBridgeAt {n : ℕ} :
    Continuous (fun z : HermitianBridgeDrivers n × UnitTime => hermitianBridgeAt z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have h (k : Bool × Fin n × Fin n) :
      Continuous (fun z : HermitianBridgeDrivers n × UnitTime => (z.1 k z.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_eval.comp
      (((continuous_apply k).comp continuous_fst).prodMk continuous_snd))
  have hUpper (i j : Fin n) :
      Continuous (fun z : HermitianBridgeDrivers n × UnitTime => upperEntry z.1 z.2 i j) := by
    unfold upperEntry
    exact ((h _).add (continuous_const.mul (h _))).div_const _
  change Continuous (fun z : HermitianBridgeDrivers n × UnitTime =>
    if i < j then upperEntry z.1 z.2 i j else
      if j < i then conj (upperEntry z.1 z.2 j i) else (z.1 (false, i, i) z.2 : ℂ))
  split_ifs
  · exact hUpper _ _
  · exact Complex.continuous_conj.comp (hUpper _ _)
  · exact h _

theorem hermitianBridgeAt_entry_norm_le {n : ℕ} (f : HermitianBridgeDrivers n)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ k, ‖f k‖ ≤ M) (t : UnitTime) (i j : Fin n) :
    ‖(hermitianBridgeAt f t).val i j‖ ≤ 2 * M := by
  have hEval (k : Bool × Fin n × Fin n) : ‖f k t‖ ≤ M :=
    (ContinuousMap.norm_coe_le_norm (f k) t).trans (h k)
  have hUpper (i j : Fin n) : ‖upperEntry f t i j‖ ≤ 2 * M := by
    unfold upperEntry
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mpr
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact (add_le_add (hEval _) (hEval _)).trans (by
      rw [← two_mul]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (by norm_num)))
  change ‖if i < j then upperEntry f t i j else
      if j < i then conj (upperEntry f t j i) else (f (false, i, i) t : ℂ)‖ ≤ 2 * M
  split_ifs
  · exact hUpper _ _
  · rw [Complex.norm_conj]
    exact hUpper _ _
  · rw [Complex.norm_real]
    linarith only [hEval (false, i, i), hM]

abbrev HermitianEigenPath (n : ℕ) := C(UnitTime, Fin (Fintype.card (Fin n)) → ℝ)

instance (n : ℕ) : MeasurableSpace (HermitianEigenPath n) := borel _
instance (n : ℕ) : BorelSpace (HermitianEigenPath n) := ⟨rfl⟩

set_option maxHeartbeats 1200000 in
/-- The continuous path of ordered eigenvalues of the Hermitian bridge. -/
def hermitianBridgeEigenPath {n : ℕ} (f : HermitianBridgeDrivers n) : HermitianEigenPath n :=
  ⟨fun t => sortedEigenvalues (hermitianBridgeAt f t),
    by
      have h : Continuous (fun t : UnitTime => (f, t)) :=
        continuous_const.prodMk continuous_id
      let g (z : HermitianBridgeDrivers n × UnitTime) := hermitianBridgeAt z.1 z.2
      let e (A : HermitianMatrix (Fin n)) := sortedEigenvalues A
      change Continuous (e ∘ g ∘ fun t => (f, t))
      have hg : Continuous g := continuous_hermitianBridgeAt (n := n)
      have he : Continuous e := continuous_sortedEigenvalues
      exact he.comp (hg.comp h)⟩

theorem continuous_hermitianBridgeEigenPath {n : ℕ} :
    Continuous (hermitianBridgeEigenPath (n := n)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_sortedEigenvalues.comp continuous_hermitianBridgeAt

/-- Law of the ordered eigenvalue path of the pinned Hermitian bridge. -/
def hermitianBridgeEigenMeasure (n : ℕ) : Measure (HermitianEigenPath n) :=
  (hermitianBridgeDriverMeasure n).map hermitianBridgeEigenPath

instance (n : ℕ) : IsProbabilityMeasure (hermitianBridgeEigenMeasure n) :=
  Measure.isProbabilityMeasure_map continuous_hermitianBridgeEigenPath.measurable.aemeasurable

private theorem hermitianBridgeAt_eq_zero {n : ℕ} (f : HermitianBridgeDrivers n)
    (t : UnitTime) (h : ∀ k, f k t = 0) : (hermitianBridgeAt f t).val = 0 := by
  ext i j
  change (if i < j then upperEntry f t i j else
      if j < i then conj (upperEntry f t j i) else (f (false, i, i) t : ℂ)) = 0
  simp [upperEntry, h]

private theorem hermitianBridgeEigenPath_eq_zero {n : ℕ} (f : HermitianBridgeDrivers n)
    (t : UnitTime) (h : ∀ k, f k t = 0) : hermitianBridgeEigenPath f t = 0 := by
  funext i
  change sortedEigenvalues (hermitianBridgeAt f t) i = 0
  have hB := sq_sortedEigenvalues_le_trace_mul_self (hermitianBridgeAt f t) i
  rw [hermitianBridgeAt_eq_zero f t h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re] at hB
  by_contra hne
  exact hB.not_gt (sq_pos_of_ne_zero hne)

theorem hermitianBridgeEigenMeasure_endpoints_ae (n : ℕ) :
    ∀ᵐ f ∂hermitianBridgeEigenMeasure n, f unitTimeZero = 0 ∧ f unitTimeOne = 0 := by
  have h : ∀ᵐ f ∂hermitianBridgeDriverMeasure n,
      ∀ k, f k unitTimeZero = 0 ∧ f k unitTimeOne = 0 := by
    rw [ae_all_iff]
    intro k
    have hK := measurePreserving_eval (fun _ : Bool × Fin n × Fin n => brownianUnitBridgeMeasure) k
    exact hK.quasiMeasurePreserving.ae brownianUnitBridgeMeasure_endpoints_ae
  rw [hermitianBridgeEigenMeasure, ae_map_iff continuous_hermitianBridgeEigenPath.measurable.aemeasurable]
  · filter_upwards [h] with f hf
    exact ⟨hermitianBridgeEigenPath_eq_zero _ _ (fun k => (hf k).1),
      hermitianBridgeEigenPath_eq_zero _ _ (fun k => (hf k).2)⟩
  · exact (isClosed_eq (continuous_eval_const (x := unitTimeZero)) continuous_const).measurableSet.inter
      (isClosed_eq (continuous_eval_const (x := unitTimeOne)) continuous_const).measurableSet

end

end SixVertexJams.Dyson
