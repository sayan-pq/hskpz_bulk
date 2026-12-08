import SixVertexJams.GeometricRainsIdentity
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independent increments and entries of a geometric rectangle -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

def geometricLaw (p : ℝ≥0∞) : Measure ℕ :=
  Measure.sum fun k : ℕ => geometricWeight p k • Measure.dirac k

theorem geometricLaw_apply_singleton (p : ℝ≥0∞) (k : ℕ) :
    geometricLaw p {k} = geometricWeight p k := by
  rw [geometricLaw, Measure.sum_apply _ (measurableSet_singleton k)]
  rw [tsum_eq_single k]
  · simp [Measure.smul_apply]
  · intro j hj
    simp [Measure.smul_apply, hj]

theorem isProbabilityMeasure_geometricLaw {p : ℝ≥0∞} (hp : p < 1) :
    IsProbabilityMeasure (geometricLaw p) := by
  constructor
  rw [geometricLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, geometricWeight]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.mul_inv_cancel (tsub_pos_of_lt hp).ne' (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne]

theorem geometricLaw_zero : geometricLaw 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro k
  rw [geometricLaw_apply_singleton]
  cases k <;> simp [geometricWeight, Measure.dirac_apply']

def geometricVectorLaw (m : ℕ) (p : ℝ≥0∞) : Measure (Fin m → ℕ) :=
  Measure.pi fun _ => geometricLaw p

def geometricBulkLaw (m n : ℕ) (d : ℝ≥0∞) : Measure (Fin n → Fin m → ℕ) :=
  Measure.pi fun _ => geometricVectorLaw m d

theorem isProbabilityMeasure_geometricVectorLaw (m : ℕ) {p : ℝ≥0∞} (hp : p < 1) :
    IsProbabilityMeasure (geometricVectorLaw m p) := by
  letI := isProbabilityMeasure_geometricLaw hp
  unfold geometricVectorLaw
  infer_instance

theorem isProbabilityMeasure_geometricBulkLaw (m n : ℕ) {d : ℝ≥0∞} (hd : d < 1) :
    IsProbabilityMeasure (geometricBulkLaw m n d) := by
  letI := isProbabilityMeasure_geometricVectorLaw m hd
  unfold geometricBulkLaw
  infer_instance

private theorem singleton_eq_pi {ι : Type*} {α : ι → Type*} (x : ∀ i, α i) :
    ({x} : Set (∀ i, α i)) = univ.pi (fun i => {x i}) := by
  ext y
  simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
  exact funext_iff

theorem geometricVectorLaw_apply_singleton {m : ℕ} {p : ℝ≥0∞} (hp : p < 1) (x : Fin m → ℕ) :
    geometricVectorLaw m p {x} = ∏ i, geometricWeight p (x i) := by
  letI := isProbabilityMeasure_geometricLaw hp
  simp [geometricVectorLaw, singleton_eq_pi, Measure.pi_pi, geometricLaw_apply_singleton]

theorem geometricBulkLaw_apply_singleton {m n : ℕ} {d : ℝ≥0∞} (hd : d < 1) (w : Fin n → Fin m → ℕ) :
    geometricBulkLaw m n d {w} = ∏ j, ∏ i, geometricWeight d (w j i) := by
  letI := isProbabilityMeasure_geometricVectorLaw m hd
  simp_rw [geometricBulkLaw, singleton_eq_pi w, Measure.pi_pi, geometricVectorLaw_apply_singleton hd]

theorem geometricVectorLaw_zero (m : ℕ) :
    geometricVectorLaw m 0 = Measure.dirac (0 : Fin m → ℕ) := by
  apply Measure.ext_of_singleton
  intro x
  rw [geometricVectorLaw_apply_singleton (p := 0) zero_lt_one]
  by_cases hx : x = 0
  · subst x
    simp [geometricWeight]
  · have h : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [geometricWeight, hi])]
    simp [Ne.symm hx]

theorem rectangleLaw_eq_prod (m n : ℕ) {p v d : ℝ≥0∞}
    (hp : p < 1) (hv : v < 1) (hd : d < 1) :
    rectangleLaw m n p v d =
      (geometricVectorLaw m p).prod ((geometricVectorLaw n v).prod (geometricBulkLaw m n d)) := by
  letI := isProbabilityMeasure_geometricVectorLaw m hp
  letI := isProbabilityMeasure_geometricVectorLaw n hv
  letI := isProbabilityMeasure_geometricBulkLaw m n hd
  apply Measure.ext_of_singleton
  rintro ⟨h, v', w⟩
  have hAtom : rectangleLaw m n p v d {(h, v', w)} = rectangleWeight m n p v d (h, v', w) := by
    rw [rectangleLaw, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single (h, v', w)]
    · simp [Measure.smul_apply]
    · intro z hz
      simp [Measure.smul_apply, hz]
  rw [hAtom,
    show ({(h, v', w)} : Set (Rectangle m n)) = {h} ×ˢ ({v'} ×ˢ {w}) by ext; simp,
    Measure.prod_prod, Measure.prod_prod, geometricVectorLaw_apply_singleton hp,
    geometricVectorLaw_apply_singleton hv, geometricBulkLaw_apply_singleton hd]
  rfl

def clearBoundary {m n : ℕ} (x : Rectangle m n) : Rectangle m n := (0, 0, x.2.2)

/-- Erasing the boundary leaves the original bulk, independent of the boundary parameters. -/
theorem rectangleLaw_map_clearBoundary (m n : ℕ) {p v d : ℝ≥0∞}
    (hp : p < 1) (hv : v < 1) (hd : d < 1) :
    (rectangleLaw m n p v d).map clearBoundary = rectangleLaw m n 0 0 d := by
  letI := isProbabilityMeasure_geometricVectorLaw m hp
  letI := isProbabilityMeasure_geometricVectorLaw n hv
  letI := isProbabilityMeasure_geometricVectorLaw m (p := 0) zero_lt_one
  letI := isProbabilityMeasure_geometricVectorLaw n (p := 0) zero_lt_one
  letI := isProbabilityMeasure_geometricBulkLaw m n hd
  rw [rectangleLaw_eq_prod m n hp hv hd, rectangleLaw_eq_prod m n zero_lt_one zero_lt_one hd]
  change ((geometricVectorLaw m p).prod ((geometricVectorLaw n v).prod
    (geometricBulkLaw m n d))).map (Prod.map (fun _ : Fin m → ℕ => (0 : Fin m → ℕ))
      (Prod.map (fun _ : Fin n → ℕ => (0 : Fin n → ℕ)) id)) = _
  rw [← Measure.map_prod_map _ _ measurable_const
    (measurable_const.prodMap measurable_id), ← Measure.map_prod_map _ _ measurable_const measurable_id,
    Measure.map_const, Measure.map_const, Measure.map_id, measure_univ, measure_univ,
    one_smul, one_smul, geometricVectorLaw_zero, geometricVectorLaw_zero]

theorem geometricBulkLaw_map_zeroBoundary (m n : ℕ) {d : ℝ≥0∞} (hd : d < 1) :
    (geometricBulkLaw m n d).map (fun w : Fin n → Fin m → ℕ => ((0, 0, w) : Rectangle m n)) =
      rectangleLaw m n 0 0 d := by
  rw [rectangleLaw_eq_prod m n zero_lt_one zero_lt_one hd, geometricVectorLaw_zero,
    geometricVectorLaw_zero, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

end

end SixVertexJams.GeometricLPP
