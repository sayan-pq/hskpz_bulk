import SixVertexJams.GeometricRoundedMeshLaws

/-!
# Exact sampling of geometric mesh maxima
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

local instance (j : ℕ) : Nonempty (RoundedMeshLabel j) :=
  ⟨Sum.inr ⟨0, roundedMeshCount_pos j⟩⟩

theorem criticalRectangleLaw_map_roundedLowerMesh
    (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (r T : ℝ) (j n : ℕ) :
    (criticalRectangleLaw q hq h₁ (-r) 0 n : Measure (Rectangle (n+1) (n+1))).map
      (fun x => Finset.univ.sup' Finset.univ_nonempty (fun i : RoundedMeshLabel j =>
        centeredExitScore q x (roundedMeshOldTarget q T j n i))) =
      (roundedLowerMeshLaw q hq h₁ r T j n : Measure ℝ) :=
  criticalRectangleLaw_map_meshTotal q hq h₁ (-r) 0 (roundedMeshOldTarget q T j n)

theorem oldBoundaryAtMesh_futureTarget {q T : ℝ} (j n : ℕ)
    (x : Rectangle (n+1) (n+1)) (i : RoundedMeshLabel j) :
    oldBoundaryAtMesh q x (roundedMeshFutureTarget q T j n i) =
      centeredExitBoundary q x.1 x.2.1 (roundedMeshOldTarget q T j n i) := by
  cases i <;> rfl

theorem criticalRectangleLaw_prod_map_roundedUpperMesh
    (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (r T : ℝ) (j n : ℕ) :
    ((criticalRectangleLaw q hq h₁ (-r) 0 n : Measure (Rectangle (n+1) (n+1))).prod
      (freshCellLaw (n+1) (roundedMeshFuture j n+1) (diagonalBulkParameter q))).map
      (fun y => Finset.univ.sup' Finset.univ_nonempty (fun i : RoundedMeshLabel j =>
        enlargedMeshScore q y.1 (joinSquareBulk y.1.2.2 y.2) (roundedMeshFutureTarget q T j n i))) =
      (roundedUpperMeshLaw q hq h₁ r T j n : Measure ℝ) := by
  let m := roundedMeshFuture j n
  let p := criticalBoundaryParameter q (-r) (n+1)
  let v := criticalBoundaryParameter q 0 (n+1)
  let d := diagonalBulkParameter q
  have hP := criticalBoundaryParameter_lt_one hq h₁ (-r) (n+1)
  have hV := criticalBoundaryParameter_lt_one hq h₁ 0 (n+1)
  have hD := diagonalBulkParameter_lt_one h₁
  haveI := isProbabilityMeasure_geometricVectorLaw (n+1) hP
  haveI := isProbabilityMeasure_geometricVectorLaw (n+1) hV
  haveI := isProbabilityMeasure_geometricBulkLaw (m+1) (m+1) hD
  let c := geometricEdgeVertical q (m+1) / geometricEdgeVertical q (n+1)
  let join (z : Rectangle (n+1) (n+1) × (FreshCell (n+1) (m+1) → ℕ)) :=
    (z.1.1,z.1.2.1,joinSquareBulk z.1.2.2 z.2)
  let u := (MeasurableEquiv.prodAssoc :
    (((Fin (n+1) → ℕ) × (Fin (n+1) → ℕ)) × (Fin (m+1) → Fin (m+1) → ℕ))
      ≃ᵐ ((Fin (n+1) → ℕ) × (Fin (n+1) → ℕ) × (Fin (m+1) → Fin (m+1) → ℕ)))
  let F (w : (Fin (n+1) → ℕ) × (Fin (n+1) → ℕ)) (i : RoundedMeshLabel j) :=
    centeredExitBoundary q w.1 w.2 (roundedMeshOldTarget q T j n i)
  let G (w : Fin (m+1) → Fin (m+1) → ℕ) (i : RoundedMeshLabel j) :=
    centeredExitBulk q w (roundedMeshFutureTarget q T j n i)
  let H := meshTotal (ι := RoundedMeshLabel j) c
  have hH : Measurable H := (continuous_meshTotal.comp (continuous_const.prodMk continuous_id)).measurable
  let μ := (rectangleLaw (n+1) (n+1) p v d).prod (freshCellLaw (n+1) (m+1) d)
  let ν := ((geometricVectorLaw (n+1) p).prod (geometricVectorLaw (n+1) v)).prod
    (geometricBulkLaw (m+1) (m+1) d)
  have hMap : μ.map (u.symm ∘ join) = ν := by
    rw [← Measure.map_map u.symm.measurable (measurable_of_countable join)]
    change (((rectangleLaw (n+1) (n+1) p v d).prod _).map join).map u.symm = ν
    rw [map_joinSquareBulk_keepBoundary (n+1) (m+1)
      (Nat.succ_le_succ (Nat.le_add_right _ _)) hP hV hD]
    exact (measurePreserving_prodAssoc _ _ _).symm.map_eq
  let L (y : Rectangle (n+1) (n+1) × (FreshCell (n+1) (m+1) → ℕ)) :=
    Finset.univ.sup' Finset.univ_nonempty (fun i : RoundedMeshLabel j =>
      enlargedMeshScore q y.1 (joinSquareBulk y.1.2.2 y.2) (roundedMeshFutureTarget q T j n i))
  have hL : L = H ∘ Prod.map F G ∘ u.symm ∘ join := by
    funext y
    change Finset.univ.sup' Finset.univ_nonempty (fun i : RoundedMeshLabel j =>
      enlargedMeshScore q y.1 (joinSquareBulk y.1.2.2 y.2) (roundedMeshFutureTarget q T j n i)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : RoundedMeshLabel j => F (y.1.1,y.1.2.1) i +
        c * G (joinSquareBulk y.1.2.2 y.2) i)
    congr 1
    funext i
    rw [enlargedMeshScore_eq_scaled_bulk hq h₁, oldBoundaryAtMesh_futureTarget]
  change μ.map L = ((((geometricVectorLaw (n+1) p).prod (geometricVectorLaw (n+1) v)).map F).prod
    ((geometricBulkLaw (m+1) (m+1) d).map G)).map H
  rw [Measure.map_prod_map _ _ (measurable_of_countable F) (measurable_of_countable G),
    Measure.map_map hH ((measurable_of_countable F).prodMap (measurable_of_countable G))]
  rw [hL, ← Function.comp_assoc, ← Measure.map_map (hH.comp ((measurable_of_countable F).prodMap
    (measurable_of_countable G))) (u.symm.measurable.comp (measurable_of_countable join)), hMap]

end

end SixVertexJams.GeometricLPP
