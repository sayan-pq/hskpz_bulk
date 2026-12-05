module

public import HalfSpaceKPZ.Polymer.HermiteRawOrderedGrid

/-! # Physical OU coordinates of the finite Hermite path law -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Undo the Hermite edge spatial and temporal scaling in each rank. -/
@[expose] def hermitePhysicalPaths (n : ℕ) (f : C(Fin (n+1) × ℝ,ℝ)) : C(Fin (n+1) × ℝ,ℝ) :=
  hermiteSoftEdgeSpatialMesh (n+1) •
    f.comp ⟨fun p ↦ (p.1,p.2/hermiteSoftEdgeTimeMesh (n+1)),continuous_fst.prodMk (continuous_snd.div_const _)⟩ +
    ContinuousMap.const _ (2*√((n+1:ℕ):ℝ))

theorem continuous_hermitePhysicalPaths (n : ℕ) : Continuous (hermitePhysicalPaths n) := by
  let E : C(Fin (n+1) × ℝ,Fin (n+1) × ℝ) :=
    ⟨fun p ↦ (p.1,p.2/hermiteSoftEdgeTimeMesh (n+1)),continuous_fst.prodMk (continuous_snd.div_const _)⟩
  change Continuous (fun (f : C(Fin (n+1) × ℝ,ℝ)) ↦ hermiteSoftEdgeSpatialMesh (n+1) • f.comp E +
    ContinuousMap.const _ (2*√((n+1:ℕ):ℝ)))
  have hComp : Continuous (fun f : C(Fin (n+1) × ℝ,ℝ) ↦ f.comp E) := ContinuousMap.continuous_precomp E
  have hScale : Continuous (fun f : C(Fin (n+1) × ℝ,ℝ) ↦ hermiteSoftEdgeSpatialMesh (n+1) • f.comp E) :=
    (continuous_const_smul (hermiteSoftEdgeSpatialMesh (n+1)) :
      Continuous (fun f : C(Fin (n+1) × ℝ,ℝ) ↦ hermiteSoftEdgeSpatialMesh (n+1) • f)).comp hComp
  exact hScale.add continuous_const

/-- Actual finite ranked Hermite paths in unscaled OU coordinates. -/
@[expose] def hermitePhysicalPathLaw (n : ℕ) : ProbabilityMeasure C(Fin (n+1) × ℝ,ℝ) :=
  (hermiteFiniteRankPathLaw n n).map (hermitePhysicalPaths n)

theorem hermitePhysicalTimeMesh_pos (n : ℕ) : 0 < hermiteSoftEdgeTimeMesh (n+1) := by
  unfold hermiteSoftEdgeTimeMesh
  positivity

/-- The ordinary ascending OU determinant density on any physical time grid. -/
theorem map_hermitePhysicalPathLaw_orderedGrid_eq_withDensity {k : ℕ} (n : ℕ)
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) :
    (hermitePhysicalPathLaw n).toMeasure.map (fun f j (i : Fin (n+1)) ↦ f (i.rev,t j)) =
      (volume.restrict (strictOUGridChamber (Fin (k+1)) (n+1))).withDensity
        (fun z ↦ ENNReal.ofReal (orderedOUChainDensity t z)) := by
  let b := hermiteSoftEdgeTimeMesh (n+1)
  have hb : 0 < b := hermitePhysicalTimeMesh_pos n
  let τ (j : Fin (k+1)) := t j/b
  have hτ : StrictMono τ := fun _ _ h ↦ div_lt_div_of_pos_right (ht h) hb
  have mE : Measurable (fun (f : C(Fin (n+1) × ℝ,ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) ↦ f (i.rev,t j)) :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have hTime : (fun j ↦ hermiteSoftEdgeTimeMesh (n+1)*τ j) = t := by
    funext j
    change b*(t j/b) = t j
    exact mul_div_cancel₀ _ hb.ne'
  rw [hermitePhysicalPathLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map mE (continuous_hermitePhysicalPaths n).measurable]
  change (hermiteFiniteRankPathLaw n n).toMeasure.map (rawHermiteOrderedGrid n τ) = _
  rw [map_hermiteFiniteRankPathLaw_rawOrderedGrid_eq_withDensity n τ hτ,hTime]

/-- At each deterministic time the actual finite OU ranks are strictly ordered. -/
theorem ae_hermitePhysicalPathLaw_strictAnti_at (n : ℕ) (s : ℝ) :
    ∀ᵐ f ∂(hermitePhysicalPathLaw n).toMeasure, StrictAnti (fun i ↦ f (i,s)) := by
  let E (f : C(Fin (n+1) × ℝ,ℝ)) (_ : Fin 1) (i : Fin (n+1)) := f (i.rev,s)
  have mE : Measurable E := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have he := map_hermitePhysicalPathLaw_orderedGrid_eq_withDensity (k := 0) n (fun _ ↦ s)
    (by intro i j hij; have hi := i.isLt; have hj := j.isLt; have hlt : i.val < j.val := hij; omega)
  change (hermitePhysicalPathLaw n).toMeasure.map E = _ at he
  have h := ae_restrict_mem (μ := (volume : Measure (Fin 1 → Fin (n+1) → ℝ)))
    (measurableSet_strictOUGridChamber (J := Fin 1) (n := n+1))
  have hC : ∀ᵐ z ∂(hermitePhysicalPathLaw n).toMeasure.map E,
      z ∈ strictOUGridChamber (Fin 1) (n+1) := by
    rw [he]
    exact withDensity_absolutelyContinuous _ _ h
  filter_upwards [ae_of_ae_map mE.aemeasurable hC] with f hf
  intro i j hij
  have hRev := Fin.rev_lt_rev.mpr hij
  simpa only [E,Fin.rev_rev] using hf 0 hRev

end HalfSpaceKPZ.Polymer
