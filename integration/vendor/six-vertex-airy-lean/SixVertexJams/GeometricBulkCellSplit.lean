import SixVertexJams.GeometricRectangleRestriction
import Mathlib.Data.Fin.Embedding

/-! # Splitting an enlarged geometric square into old and fresh cells -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory Finset
open scoped ENNReal BigOperators

noncomputable section

def originalCell {M : ℕ} (N : ℕ) (z : Fin M × Fin M) : Prop :=
  z.1.val < N ∧ z.2.val < N

abbrev FreshCell (N M : ℕ) := {z : Fin M × Fin M // ¬originalCell N z}

instance (N M : ℕ) : DecidablePred (@originalCell M N) :=
  fun z => inferInstanceAs (Decidable (z.1.val < N ∧ z.2.val < N))

def freshCellLaw (N M : ℕ) (d : ℝ≥0∞) : Measure (FreshCell N M → ℕ) :=
  Measure.pi fun _ => geometricLaw d

theorem isProbabilityMeasure_freshCellLaw (N M : ℕ) {d : ℝ≥0∞} (hd : d < 1) :
    IsProbabilityMeasure (freshCellLaw N M d) := by
  letI := isProbabilityMeasure_geometricLaw hd
  unfold freshCellLaw
  infer_instance

def joinSquareBulk {N M : ℕ}
    (pre : Fin N → Fin N → ℕ) (post : FreshCell N M → ℕ) (j i : Fin M) : ℕ :=
  if h : originalCell N (j, i) then pre ⟨j.val, h.1⟩ ⟨i.val, h.2⟩ else post ⟨(j,i), h⟩

private theorem freshCellLaw_apply_singleton (N M : ℕ) {d : ℝ≥0∞}
    (hd : d < 1) (f : FreshCell N M → ℕ) :
    freshCellLaw N M d {f} = ∏ i, geometricWeight d (f i) := by
  letI := isProbabilityMeasure_geometricLaw hd
  have h : ({f} : Set (FreshCell N M → ℕ)) = Set.univ.pi (fun i => {f i}) := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact funext_iff
  rw [freshCellLaw, h, Measure.pi_pi]
  simp only [geometricLaw_apply_singleton]

theorem map_joinSquareBulk (N M : ℕ) (hNM : N ≤ M) {d : ℝ≥0∞} (hd : d < 1) :
    ((geometricBulkLaw N N d).prod (freshCellLaw N M d)).map
      (fun p => joinSquareBulk p.1 p.2) = geometricBulkLaw M M d := by
  classical
  letI := isProbabilityMeasure_geometricBulkLaw N N hd
  letI := isProbabilityMeasure_freshCellLaw N M hd
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  let a : Fin N → Fin N → ℕ := fun j i => w (Fin.castLE hNM j) (Fin.castLE hNM i)
  let b : FreshCell N M → ℕ := fun z => w z.val.1 z.val.2
  have hAtom : (fun p : (Fin N → Fin N → ℕ) × (FreshCell N M → ℕ) =>
      joinSquareBulk p.1 p.2) ⁻¹' {w} = {a} ×ˢ {b} := by
    ext p
    change joinSquareBulk p.1 p.2 = w ↔ p.1 = a ∧ p.2 = b
    constructor
    · intro h
      constructor
      · funext j i
        have hh := congrFun (congrFun h (Fin.castLE hNM j)) (Fin.castLE hNM i)
        simpa [joinSquareBulk, originalCell, j.isLt, i.isLt, a] using hh
      · funext z
        have hh := congrFun (congrFun h z.val.1) z.val.2
        simpa only [joinSquareBulk, show ¬originalCell N (z.val.1,z.val.2) from z.property,
          dif_neg, b] using hh
    · rintro ⟨ha,hb⟩
      rw [ha, hb]
      funext j i
      by_cases h : originalCell N (j,i)
      · rw [joinSquareBulk, dif_pos h]
        rfl
      · rw [joinSquareBulk, dif_neg h]
  rw [hAtom, Measure.prod_prod, geometricBulkLaw_apply_singleton hd,
    freshCellLaw_apply_singleton N M hd, geometricBulkLaw_apply_singleton hd]
  let e : Fin N × Fin N ≃ {p : Fin M × Fin M // originalCell N p} :=
    { toFun := fun z => ⟨(Fin.castLE hNM z.1, Fin.castLE hNM z.2), ⟨z.1.isLt,z.2.isLt⟩⟩
      invFun := fun z => (⟨z.val.1.val, z.property.1⟩, ⟨z.val.2.val, z.property.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let F : Fin M × Fin M → ℝ≥0∞ := fun z => geometricWeight d (w z.1 z.2)
  have ha : (∏ j, ∏ i, geometricWeight d (a j i)) =
      ∏ z : {p : Fin M × Fin M // originalCell N p}, F z.val := by
    calc
      _ = ∏ z : Fin N × Fin N, geometricWeight d (a z.1 z.2) :=
        (Fintype.prod_prod_type (fun z : Fin N × Fin N => geometricWeight d (a z.1 z.2))).symm
      _ = _ := Fintype.prod_equiv e _ _ (fun _ => rfl)
  rw [ha]
  simpa only [F, b, Fintype.prod_prod_type] using
    Fintype.prod_subtype_mul_prod_subtype (@originalCell M N) F

private theorem measurePreserving_curryGeometricBulk (m n : ℕ) {d : ℝ≥0∞} (hd : d < 1) :
    MeasurePreserving (fun w : Fin n × Fin m → ℕ => fun j i => w (j,i))
      (Measure.pi fun _ => geometricLaw d) (geometricBulkLaw m n d) := by
  letI := isProbabilityMeasure_geometricLaw hd
  refine ⟨measurable_of_countable _, ?_⟩
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    geometricBulkLaw_apply_singleton hd]
  have h : (fun w : Fin n × Fin m → ℕ => fun j i => w (j,i)) ⁻¹' {x} =
      Set.univ.pi (fun z : Fin n × Fin m => {x z.1 z.2}) := by
    ext w
    constructor
    · intro hw
      change (fun j i => w (j,i)) = x at hw
      intro z _
      exact congrFun (congrFun hw z.1) z.2
    · intro hw
      change (fun j i => w (j,i)) = x
      funext j i
      exact hw (j,i) (Set.mem_univ _)
  rw [h, Measure.pi_pi]
  simp only [geometricLaw_apply_singleton, Fintype.prod_prod_type]

/-- Every translated rectangular array of fresh cells has the homogeneous
rectangle law, independently of the original square. -/
theorem measurePreserving_readFreshRectangle {N M m n : ℕ} (e : Fin n × Fin m ↪ FreshCell N M)
    {d : ℝ≥0∞} (hd : d < 1) :
    MeasurePreserving (fun f : FreshCell N M → ℕ => fun j i => f (e (j,i)))
      (freshCellLaw N M d) (geometricBulkLaw m n d) := by
  letI := isProbabilityMeasure_geometricLaw hd
  exact (measurePreserving_curryGeometricBulk m n hd).comp
    (measurePreserving_pi_embedding e (geometricLaw d))

end

end SixVertexJams.GeometricLPP
