import SixVertexJams.GeometricMeshContinuation
import SixVertexJams.GeometricLPPExitScores

/-! # An upper bound by a mesh of enlarged exits -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory Finset
open scoped ENNReal

noncomputable section

structure RoundedExitMesh (n m : ℕ) where
  left : Fin (n+1) → Fin (m+1)
  right : Fin (n+1) → Fin (m+1)
  left_le : ∀ a, (left a).val ≤ a.val
  right_le : ∀ a, (right a).val ≤ a.val

def RoundedExitMesh.target {n m : ℕ} (mesh : RoundedExitMesh n m) :
    AxisEntrance n n → AxisEntrance m m :=
  Sum.map mesh.left mesh.right

theorem RoundedExitMesh.target_le {n m : ℕ} (mesh : RoundedExitMesh n m) (a : AxisEntrance n n) :
    exitIndex (mesh.target a) ≤ exitIndex a := by
  cases a with
  | inl a => exact Nat.succ_le_succ (mesh.left_le a)
  | inr a => exact Nat.succ_le_succ (mesh.right_le a)

def RoundedExitMesh.continuationHeight {n m : ℕ} (mesh : RoundedExitMesh n m)
    (hm : n < m) (post : FreshCell (n+1) (m+1) → ℕ) : AxisEntrance n n → ℕ
  | .inl a =>
    let t := mesh.left a
    let i := n-a.val
    let j := m-t.val
    have ht := mesh.left_le a
    let e := readFreshRect (width := j-i+1) (height := m-n)
      i (n+1) (by dsimp [j, t]; omega) (by omega) (Or.inr le_rfl)
    interiorHeight (gridWeight (e post)) (j-i) (m-n-1)
  | .inr a =>
    let t := mesh.right a
    let i := n-a.val
    let j := m-t.val
    have ht := mesh.right_le a
    let e := readFreshRect (width := m-n) (height := j-i+1)
      (n+1) i (by omega) (by dsimp [j, t]; omega) (Or.inl le_rfl)
    interiorHeight (gridWeight (e post)) (m-n-1) (j-i)

theorem RoundedExitMesh.append_le {n m : ℕ} (mesh : RoundedExitMesh n m) (hm : n < m)
    (pre : Fin (n+1) → Fin (n+1) → ℕ) (post : FreshCell (n+1) (m+1) → ℕ)
    (a : AxisEntrance n n) :
    exitBulkHeight pre a + mesh.continuationHeight hm post a ≤
      exitBulkHeight (joinSquareBulk pre post) (mesh.target a) := by
  cases a with
  | inl a =>
    have ht := mesh.left_le a
    simpa only [exitBulkHeight, Sum.elim_inl, RoundedExitMesh.continuationHeight,
      RoundedExitMesh.target, Sum.map_inl] using
      mesh_horizontal_append hm pre post (i := n-a.val) (j := m-(mesh.left a).val)
        (by omega) (by omega) (by omega)
  | inr a =>
    have ht := mesh.right_le a
    simpa only [exitBulkHeight, Sum.elim_inr, RoundedExitMesh.continuationHeight,
      RoundedExitMesh.target, Sum.map_inr] using
      mesh_vertical_append hm pre post (i := n-a.val) (j := m-(mesh.right a).val)
        (by omega) (by omega) (by omega)

def RoundedExitMesh.centeredContinuation {n m : ℕ} (mesh : RoundedExitMesh n m) (hm : n < m)
    (q : ℝ) (post : FreshCell (n+1) (m+1) → ℕ) (a : AxisEntrance n n) : ℝ :=
  ((mesh.continuationHeight hm post a : ℝ) - geometricBoundaryMean q *
    (2*((m:ℝ)-n) + exitIndex a - exitIndex (mesh.target a) + 1)) / geometricEdgeVertical q (n+1)

/-- The old boundary evaluated at a target entrance, divided by the old
height scale. All rounded targets stay within the old boundary. -/
def oldBoundaryAtMesh {n m : ℕ} (q : ℝ) (x : Rectangle (n+1) (n+1))
    (a : AxisEntrance m m) : ℝ :=
  ((Sum.elim (fun i => gridBoundary x.1 (i.val+1)) (fun j => gridBoundary x.2.1 (j.val+1)) a : ℝ) -
    geometricBoundaryMean q * exitIndex a) / geometricEdgeVertical q (n+1)

theorem oldBoundaryAtMesh_original {n : ℕ} (q : ℝ) (x : Rectangle (n+1) (n+1))
    (a : AxisEntrance n n) :
    oldBoundaryAtMesh q x a = centeredExitBoundary q x.1 x.2.1 a := by
  cases a <;> rfl

def enlargedMeshScore {n m : ℕ} (q : ℝ) (x : Rectangle (n+1) (n+1))
    (w : Fin (m+1) → Fin (m+1) → ℕ) (a : AxisEntrance m m) : ℝ :=
  oldBoundaryAtMesh q x a +
    ((exitBulkHeight w a : ℝ) - geometricBoundaryMean q * (2 * (m+1:ℝ) - exitIndex a)) /
      geometricEdgeVertical q (n+1)

theorem enlargedMeshScore_eq_scaled_bulk {n m : ℕ} {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (x : Rectangle (n+1) (n+1)) (w : Fin (m+1) → Fin (m+1) → ℕ) (a : AxisEntrance m m) :
    enlargedMeshScore q x w a =
      oldBoundaryAtMesh q x a + (geometricEdgeVertical q (m+1) / geometricEdgeVertical q (n+1)) *
        centeredExitBulk q w a := by
  rw [enlargedMeshScore, centeredExitBulk]
  have h := geometricEdgeVertical_pos hq hq₁ (Nat.succ_pos m)
  field_simp [h.ne']

theorem centeredMeshContinuation_score_le {n m : ℕ} {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (mesh : RoundedExitMesh n m) (hm : n < m) (x : Rectangle (n+1) (n+1))
    (post : FreshCell (n+1) (m+1) → ℕ) (a : AxisEntrance n n) {ε : ℝ}
    (hBoundary : centeredExitBoundary q x.1 x.2.1 a ≤ oldBoundaryAtMesh q x (mesh.target a) + ε) :
    centeredExitScore q x a + mesh.centeredContinuation hm q post a ≤
      enlargedMeshScore q x (joinSquareBulk x.2.2 post) (mesh.target a) + ε := by
  have hScale := geometricEdgeVertical_pos hq hq₁ (Nat.succ_pos n)
  have hMean : 0 ≤ geometricBoundaryMean q := div_nonneg hq.le (sub_pos.mpr hq₁).le
  have hAppend : (exitBulkHeight x.2.2 a : ℝ) + (mesh.continuationHeight hm post a : ℝ) ≤
      (exitBulkHeight (joinSquareBulk x.2.2 post) (mesh.target a) : ℝ) := by
    exact_mod_cast mesh.append_le hm x.2.2 post a
  have h := sub_nonneg.mpr hAppend
  let b := geometricBoundaryMean q
  let S := geometricEdgeVertical q (n+1)
  have hBulk :
      centeredExitBulk q x.2.2 a + mesh.centeredContinuation hm q post a ≤
      ((exitBulkHeight (joinSquareBulk x.2.2 post) (mesh.target a) : ℝ) -
        b * (2 * (m+1:ℝ) - exitIndex (mesh.target a))) / S := by
    unfold centeredExitBulk RoundedExitMesh.centeredContinuation
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hScale.le
    dsimp only [b]
    nlinarith only [hAppend, hMean]
  unfold centeredExitScore enlargedMeshScore
  dsimp only [S, b] at hBulk
  linarith only [hBoundary, hBulk]

/-- Every crossing in the observed compact window can be extended into
one of the prescribed targets. The lower probability bound for the
fresh rectangular increment enters once, even when the source window
contains many exits. -/
theorem measure_centeredExitScore_upper_mesh {n m : ℕ} {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (mesh : RoundedExitMesh n m) (hm : n < m)
    (μ : Measure (Rectangle (n+1) (n+1))) (d : ℝ≥0∞)
    (I : Set (AxisEntrance n n)) (A : Set (Rectangle (n+1) (n+1)))
    (J : Finset (AxisEntrance m m)) (hJ : J.Nonempty)
    (hTarget : ∀ a ∈ I, mesh.target a ∈ J)
    {z C ε : ℝ} {p : ℝ≥0∞}
    (hBoundary : ∀ x ∈ A, ∀ a ∈ I,
      centeredExitBoundary q x.1 x.2.1 a ≤ oldBoundaryAtMesh q x (mesh.target a) + ε)
    (hCont : ∀ a ∈ I, p ≤ freshCellLaw (n+1) (m+1) d {post |
      -C ≤ mesh.centeredContinuation hm q post a}) :
    p * μ {x | x ∈ A ∧ ∃ a ∈ I, z ≤ centeredExitScore q x a} ≤
      (μ.prod (freshCellLaw (n+1) (m+1) d))
        {y | z - (C + ε) ≤ J.sup' hJ (enlargedMeshScore q y.1
          (joinSquareBulk y.1.2.2 y.2))} := by
  let ν := freshCellLaw (n+1) (m+1) d
  let f (a : I) (x : Rectangle (n+1) (n+1)) := centeredExitScore q x a.val
  let g (a : I) (post : FreshCell (n+1) (m+1) → ℕ) :=
    mesh.centeredContinuation hm q post a.val
  let H (y : Rectangle (n+1) (n+1) × (FreshCell (n+1) (m+1) → ℕ)) :=
    J.sup' hJ (enlargedMeshScore q y.1 (joinSquareBulk y.1.2.2 y.2))
  have hF : ∀ a x y, x ∈ A → f a x + g a y ≤ H (x,y) + ε := by
    intro a x y hx
    refine (centeredMeshContinuation_score_le hq hq₁ mesh hm x y a.val
      (hBoundary x hx a.val a.property)).trans ?_
    exact add_le_add_right (Finset.le_sup' _ (hTarget a.val a.property)) _
  have hEvent : {x | x ∈ A ∧ ∃ a ∈ I, z ≤ centeredExitScore q x a} =
      {x | x ∈ A ∧ ∃ a, z ≤ f a x} := by
    ext x
    simp only [Set.mem_setOf_eq, Subtype.exists, exists_prop, f]
  rw [hEvent]
  have h := measure_good_block_upper_mul_le_of_extension μ ν A (f := f) (g := g)
    (p := p) (z := z) (H := fun y => H y + ε) (C := C)
    ((Set.to_countable _).measurableSet) (measurable_of_countable _) hF
    (fun a => hCont _ a.property)
  refine h.trans (measure_mono ?_)
  intro y hy
  change z - C ≤ H y + ε at hy
  change z - (C + ε) ≤ H y
  linarith only [hy]

private theorem map_prod_keep_left {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] {f : β × γ → δ} (hf : Measurable f) :
    ((μ.prod ν).prod ρ).map (fun w => (w.1.1, f (w.1.2,w.2))) =
      μ.prod ((ν.prod ρ).map f) := by
  let u := (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ)
  change ((μ.prod ν).prod ρ).map (Prod.map id f ∘ u) = _
  rw [← Measure.map_map (measurable_id.prodMap hf) u.measurable,
    show ((μ.prod ν).prod ρ).map u = μ.prod (ν.prod ρ) from
      (measurePreserving_prodAssoc μ ν ρ).map_eq,
    ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]

/-- After extension, the original two boundaries retain their old laws
and are independent of the enlarged bulk. -/
theorem map_joinSquareBulk_keepBoundary (N M : ℕ) (hNM : N ≤ M) {p v d : ℝ≥0∞}
    (hp : p < 1) (hv : v < 1) (hd : d < 1) :
    ((rectangleLaw N N p v d).prod (freshCellLaw N M d)).map
      (fun z => (z.1.1,z.1.2.1,joinSquareBulk z.1.2.2 z.2)) =
      (geometricVectorLaw N p).prod
        ((geometricVectorLaw N v).prod (geometricBulkLaw M M d)) := by
  letI := isProbabilityMeasure_geometricVectorLaw N hp
  letI := isProbabilityMeasure_geometricVectorLaw N hv
  letI := isProbabilityMeasure_geometricBulkLaw N N hd
  letI := isProbabilityMeasure_freshCellLaw N M hd
  rw [rectangleLaw_eq_prod N N hp hv hd]
  let h : ((Fin N → ℕ) × (Fin N → Fin N → ℕ)) × (FreshCell N M → ℕ) →
      (Fin N → ℕ) × (Fin M → Fin M → ℕ) :=
    fun z => (z.1.1, joinSquareBulk z.1.2 z.2)
  let f : (Fin N → Fin N → ℕ) × (FreshCell N M → ℕ) → (Fin M → Fin M → ℕ) :=
    fun z => joinSquareBulk z.1 z.2
  change (((geometricVectorLaw N p).prod ((geometricVectorLaw N v).prod (geometricBulkLaw N N d))).prod
    (freshCellLaw N M d)).map (fun z => (z.1.1, h (z.1.2,z.2))) = _
  rw [map_prod_keep_left _ _ _ (measurable_of_countable h)]
  dsimp only [h]
  rw [map_prod_keep_left _ _ _ (measurable_of_countable f)]
  exact congrArg (fun ρ => (geometricVectorLaw N p).prod ((geometricVectorLaw N v).prod ρ))
    (map_joinSquareBulk N M hNM hd)

end

end SixVertexJams.GeometricLPP
