import SixVertexJams.GeometricLPPMeshLimit
import SixVertexJams.BridgeWindowBounds
import SixVertexJams.WeakSequenceTightness

/-!
# Uniform oscillation bounds for the rescaled geometric boundary walks
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory Brownian
open scoped ENNReal Topology

noncomputable section

def boundaryOscillationBad (q T δ ρ : ℝ) (n : ℕ) : Set (Rectangle (n+1) (n+1)) :=
  {x | ∃ a b : AxisEntrance n n, exitTime q n a ∈ Icc (-T) T ∧
    exitTime q n b ∈ Icc (-T) T ∧ dist (exitTime q n a) (exitTime q n b) < δ ∧
    ρ < dist (centeredExitBoundary q x.1 x.2.1 a) (centeredExitBoundary q x.1 x.2.1 b)}

theorem exists_eventually_boundaryOscillationBad_le {q : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (rL rR : ℝ) {T : ℝ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, (criticalRectangleLaw q hq h₁ rL rR n :
      Measure (Rectangle (n+1) (n+1))) (boundaryOscillationBad q T δ ρ n) ≤ ε := by
  let S := T+1
  have hTS : T < S := by dsimp only [S]; linarith
  have hS := hT.trans hTS
  let M := geometricBoundaryPrefixSize q S
  have hM := tendsto_geometricBoundaryPrefixSize_succ hq h₁ hS
  have hMS := tendsto_geometricBoundaryPrefixRatio_succ hq h₁ hS
  have hMN : Tendsto M atTop atTop := tendsto_of_size_succ (f := M) hM
  have hMS' : Tendsto (fun n => (M n : ℝ)/geometricEdgeHorizontal q n) atTop (𝓝 S) :=
    tendsto_of_size_succ (f := fun n => (M n : ℝ)/geometricEdgeHorizontal q n) hMS
  have hNext : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  let ν (n : ℕ) := criticalBoundaryWindowLaw q hq h₁ rL rR T S hS (M (n+1)) (n+1)
  have hWeak := (tendsto_criticalBoundaryWindowLaw hq h₁ rL rR T hS M hMN hMS').comp hNext
  have hTight := isTightMeasureSet_of_weak (μs := ν) hWeak
  obtain ⟨δ,hδ,hMod⟩ := exists_uniform_modulusBad_bound_of_tight hTight hε hρ
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hM.eventually_gt_atTop 0, hMS.eventually_const_lt hTS,
    hMS.eventually_const_lt (show S/2 < S by linarith)] with n hm hSize hScope
  classical
  let I := {a : AxisEntrance n n // exitTime q n a ∈ Icc (-T) T}
  let a : I → AxisEntrance n n := Subtype.val
  let t (i : I) : Icc (-T) T := ⟨exitTime q n (a i), i.property⟩
  let E (p : C(Icc (-T) T, ℝ)) (i : I) := p (t i)
  have hE : Continuous E := continuous_pi fun _ => continuous_eval_const _
  have hCut (i : I) : exitIndex (a i) ≤ M (n+1) := by
    have hi := abs_le.mpr i.property
    rw [abs_exitTime hq h₁] at hi
    have hp := geometricEdgeHorizontal_pos hq h₁ (Nat.succ_pos n)
    exact_mod_cast le_of_lt ((div_lt_div_iff_of_pos_right hp).mp (hi.trans_lt hSize))
  have hO := boundaryObservationLaw_eq_window_eval hq h₁ rL rR hS
    (m := M (n+1)) (n := n) hm (geometricBoundaryPrefixSize_le q S (n+1)) a
    hScope.le hCut (fun i => i.property)
  let B : Set (I → ℝ) := {z | ∃ i j : I,
    dist (t i) (t j) < δ ∧ ρ < dist (z i) (z j)}
  have hB : MeasurableSet B := by
    have he : B = ⋃ i : I, ⋃ j : I, {z | dist (t i) (t j) < δ ∧ ρ < dist (z i) (z j)} := by
      ext z
      simp only [B, mem_setOf_eq, mem_iUnion]
    rw [he]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
    by_cases hij : dist (t i) (t j) < δ
    · simpa only [hij, true_and] using
        (isOpen_lt continuous_const ((continuous_apply i).dist (continuous_apply j))).measurableSet
    · simp [hij]
  have hPre : E ⁻¹' B ⊆ modulusBad δ ρ := by
    rintro p ⟨i,j,hij,hp⟩
    exact ⟨t i,t j,hij,hp⟩
  have hEval : (boundaryObservationLaw q hq h₁ rL rR a : Measure (I → ℝ)) B ≤ ε := by
    rw [hO, Measure.map_apply hE.measurable hB]
    exact (measure_mono hPre).trans (hMod n)
  let u := (MeasurableEquiv.prodAssoc :
    (((Fin (n+1) → ℕ) × (Fin (n+1) → ℕ)) × (Fin (n+1) → Fin (n+1) → ℕ))
      ≃ᵐ Rectangle (n+1) (n+1))
  let μ : Measure (Rectangle (n+1) (n+1)) := criticalRectangleLaw q hq h₁ rL rR n
  let F (p : (Fin (n+1) → ℕ) × (Fin (n+1) → ℕ)) (i : I) := centeredExitBoundary q p.1 p.2 (a i)
  haveI := isProbabilityMeasure_geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter_lt_one h₁)
  have hMap : μ.map (F ∘ Prod.fst ∘ u.symm) = boundaryObservationLaw q hq h₁ rL rR a := by
    rw [← Function.comp_assoc]
    rw [← Measure.map_map (measurable_of_countable (F ∘ Prod.fst)) u.symm.measurable]
    change Measure.map (F ∘ Prod.fst) (Measure.map u.symm _) = _
    rw [criticalRectangleLaw_group_boundaries,
      ← Measure.map_map (measurable_of_countable F) measurable_fst,
      measurePreserving_fst.map_eq]
    rfl
  rw [← hMap, Measure.map_apply (measurable_of_countable _) hB] at hEval
  refine (measure_mono (t := (F ∘ Prod.fst ∘ u.symm) ⁻¹' B) ?_).trans hEval
  rintro x ⟨a,b,ha,hb,hd,hs⟩
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,hd,hs⟩

end

end SixVertexJams.GeometricLPP
