import SixVertexJams.GeometricSchurMarkBand
import SixVertexJams.GeometricLPPMeshLaws
import Mathlib.Topology.Instances.Matrix

/-! # Removing the auxiliary vacuum padding in the two marked probabilities -/

namespace SixVertexJams.GeometricLPP

open SchurProcess Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Classical

noncomputable section

lemma exitBulkLatticeMarkEvent_rank_eq {n : ℕ} {r r' : ℕ} (hr : n+1 ≤ r) (hr' : n+1 ≤ r')
    (a : AxisEntrance n n) {x : ℤ} (hx : 0 < x) :
    exitBulkLatticeMarkEvent r a x = exitBulkLatticeMarkEvent r' a x := by
  have hp : exitBulkWidth a ≤ n+1 := by cases a <;> simp [exitBulkWidth]
  ext w
  exact shapeParticles_mem_iff_of_truncated (rskGridShape_truncated_width _ _ _)
    (hp.trans hr) (hp.trans hr') hx

lemma exitBulkGapBand_rank_eq {n : ℕ} {I : Type*} {r r' : ℕ} (hr : n+1 ≤ r) (hr' : n+1 ≤ r')
    (a : I → AxisEntrance n n) (level : I → ℤ) (hLevel : ∀ i, 0 ≤ level i) (cap : ℕ) :
    latticeGapBandEvent (fun i x => exitBulkLatticeMarkEvent r (a i) x) level cap =
      latticeGapBandEvent (fun i x => exitBulkLatticeMarkEvent r' (a i) x) level cap := by
  ext w
  unfold latticeGapBandEvent
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun i => forall_congr' fun k => ?_
  rw [exitBulkLatticeMarkEvent_rank_eq hr hr' (a i) (by have h := hLevel i; omega)]

/-- The physical singleton probability is the limit of its padded diagonal entry. -/
theorem exitBulkLatticeMark_measureReal_eq_of_tendsto {q v : ℝ} (hq : 0 < q) (h₁ : q < 1)
    {n : ℕ} (a : AxisEntrance n n) {x : ℤ} (hx : 0 < x)
    (S : Finset (ℕ × ℤ)) (hp : (exitBulkFrontCut a,x) ∈ S)
    (hK : Tendsto (fun r : ℕ =>
      let word := geometricLShapeWord (n+1)
      let P := geometricBoundarySteps q hq h₁ word
      let p : S := ⟨_,hp⟩
      extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r) p p)
      atTop (𝓝 v)) :
    (geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).real
      (exitBulkLatticeMarkEvent (n+1) a x) = v := by
  apply tendsto_nhds_unique _ hK
  apply (tendsto_const_nhds (x := (geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).real
    (exitBulkLatticeMarkEvent (n+1) a x))).congr'
  filter_upwards [eventually_ge_atTop (n+1),eventually_ge_atTop (2*(geometricLShapeWord (n+1)).length)]
    with r hr hR
  rw [exitBulkLatticeMarkEvent_rank_eq le_rfl hr a hx]
  exact exitBulkLatticeMark_measureReal_eq_kernel hR hq h₁ a x hx S hp

/-- Stable void law when the determinant of padded kernels has a continuous limit. -/
theorem exitBulkGapBand_measureReal_eq_of_tendsto {q v : ℝ} (hq : 0 < q) (h₁ : q < 1)
    {n : ℕ} {I : Type*} [Fintype I] (a : I → AxisEntrance n n)
    (level : I → ℤ) (hLevel : ∀ i, 0 ≤ level i) (cap : ℕ)
    (hK : Tendsto (fun r : ℕ =>
      let S := exitBulkBandSites a level cap
      let word := geometricLShapeWord (n+1)
      let P := geometricBoundarySteps q hq h₁ word
      (1 - extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)).det)
      atTop (𝓝 v))
    (hNonneg : ∀ᶠ r : ℕ in atTop,
      let S := exitBulkBandSites a level cap
      let word := geometricLShapeWord (n+1)
      let P := geometricBoundarySteps q hq h₁ word
      0 ≤ (1 - extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)).det) :
    (geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).real
      (latticeGapBandEvent (fun i x => exitBulkLatticeMarkEvent (n+1) (a i) x) level cap) = v := by
  apply tendsto_nhds_unique _ hK
  apply (tendsto_const_nhds (x := (geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).real
    (latticeGapBandEvent (fun i x => exitBulkLatticeMarkEvent (n+1) (a i) x) level cap))).congr'
  filter_upwards [eventually_ge_atTop (n+1),eventually_ge_atTop (2*(geometricLShapeWord (n+1)).length),
    hNonneg] with r hr hR hN
  rw [exitBulkGapBand_rank_eq le_rfl hr a level hLevel]
  have h := exitBulkGapBand_measure_eq_det hR hq h₁ a level hLevel cap
  exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_ofReal hN)

end

end SixVertexJams.GeometricLPP
