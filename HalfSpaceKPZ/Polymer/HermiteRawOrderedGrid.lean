module

public import HalfSpaceKPZ.Polymer.OUOrderedConfigurationDensity
public import HalfSpaceKPZ.Polymer.HermiteRankedPathLimit

/-! # The raw OU grid read from the finite Hermite path ensemble -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

variable {k : ℕ}

/-- Read the entire finite Hermite ensemble on a common time grid, undoing
its spatial edge normalization and returning increasing configurations. -/
@[expose] def rawHermiteOrderedGrid (n : ℕ) (t : Fin (k+1) → ℝ)
    (f : C(Fin (n+1) × ℝ,ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) : ℝ :=
  hermiteSoftEdgeSpatialMesh (n+1)*f (i.rev,t j) + 2*√((n+1:ℕ):ℝ)

theorem measurable_rawHermiteOrderedGrid (n : ℕ) (t : Fin (k+1) → ℝ) :
    Measurable (rawHermiteOrderedGrid n t) := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
      ((ContinuousMap.measurable_eval (i.rev,t j)).const_mul _).add_const _

/-- The exact ordered OU cylinder of the actual continuous finite Hermite ensemble. -/
theorem map_hermiteFiniteRankPathLaw_rawOrderedGrid_eq_withDensity (n : ℕ)
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) :
    (hermiteFiniteRankPathLaw n n : Measure C(Fin (n+1) × ℝ,ℝ)).map (rawHermiteOrderedGrid n t) =
      (volume.restrict (strictOUGridChamber (Fin (k+1)) (n+1))).withDensity
        (fun z ↦ ENNReal.ofReal (orderedOUChainDensity (fun j ↦ hermiteSoftEdgeTimeMesh (n+1)*t j) z)) := by
  let J := Fin (k+1) × Fin (n+1)
  let q := Fintype.card J
  let e : J ≃ Fin q := Fintype.equivFin J
  let s (i : Fin q) := (e.symm i).1
  let rnk (i : Fin q) := (e.symm i).2.rev.val
  let r := hermiteSoftEdgeCorrelations n t ht
  let H (p : ℕ × ℝ → ℝ) (j : Fin q) := p (rnk j,t (s j))
  let Z (v : Fin q → ℝ) (j : Fin (k+1)) (i : Fin (n+1)) :=
    hermiteSoftEdgeSpatialMesh (n+1)*v (e (j,i)) + 2*√((n+1:ℕ):ℝ)
  let R (p : ℕ → Fin (n+1) → ℝ) (j : Fin (k+1)) := ascendingConfiguration (p j.val)
  have mH : Measurable H := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mZ : Measurable Z := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    ((measurable_pi_apply (e (j,i))).const_mul _).add_const _
  have hLaw : (hermiteRankedProcessLaw n).map H =
      (noncollidingOUChain (n+1) r).map (hermiteSoftEdgeRankedObservation n s rnk) :=
    hermiteRankedProcessLaw_map_eval n t ht s rnk
  have hRead : rawHermiteOrderedGrid n t ∘ restrictRankedPaths n = Z ∘ H ∘ airyRankedPathEvaluation := by
    funext w j i
    change (hermiteSoftEdgeSpatialMesh (n+1))*w i.rev.val (t j) + 2*√((n+1:ℕ):ℝ) =
      (hermiteSoftEdgeSpatialMesh (n+1))*w (e.symm (e (j,i))).2.rev.val (t (e.symm (e (j,i))).1) + 2*√((n+1:ℕ):ℝ)
    rw [Equiv.symm_apply_apply]
  have hUnscale : Z ∘ hermiteSoftEdgeRankedObservation n s rnk = R := by
    funext p j i
    have hP : 0 < hermiteSoftEdgeSpatialMesh (n+1) := by unfold hermiteSoftEdgeSpatialMesh; positivity
    have hS : s (e (j,i)) = j := by simp [s]
    have hI : rnk (e (j,i)) = i.rev.val := by simp [rnk]
    change hermiteSoftEdgeSpatialMesh (n+1)*hermiteSoftEdgeRankedObservation n s rnk p (e (j,i)) +
      2*√((n+1:ℕ):ℝ) = ascendingConfiguration (p j.val) i
    rw [hermiteSoftEdgeRankedObservation,hS,hI,dite_eq_left i.rev.isLt]
    change hermiteSoftEdgeSpatialMesh (n+1)*orderedConfiguration
      (fun a ↦ (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ * (p j.val a-2*√((n+1:ℕ):ℝ))) i.rev +
      2*√((n+1:ℕ):ℝ) = orderedConfiguration (p j.val) i.rev
    rw [orderedConfiguration_affine _ (inv_pos.mpr hP),← mul_assoc,mul_inv_cancel₀ hP.ne',one_mul,sub_add_cancel]
  have hr (j : Fin k) : (r j.val : ℝ) = Real.exp
      (-(hermiteSoftEdgeTimeMesh (n+1)*t j.succ-hermiteSoftEdgeTimeMesh (n+1)*t j.castSucc)) := by
    have hj : j.val+1 < k+1 := Nat.succ_lt_succ j.isLt
    simp only [r,hermiteSoftEdgeCorrelations,dite_eq_left hj]
    congr 1
    change -(hermiteSoftEdgeTimeMesh (n+1)*(t j.succ-t j.castSucc)) = _
    ring
  simp only [hermiteFiniteRankPathLaw,ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure]
  change ((hermiteRankedContinuousPathLaw n).map (restrictRankedPaths n)).map (rawHermiteOrderedGrid n t) = _
  rw [Measure.map_map (measurable_rawHermiteOrderedGrid n t) (measurable_restrictRankedPaths n),hRead,
    ← Measure.map_map mZ (mH.comp measurable_airyRankedPathEvaluation),
    ← Measure.map_map mH measurable_airyRankedPathEvaluation,
    hermiteRankedContinuousPathLaw_map_eval,hLaw,
    Measure.map_map mZ (measurable_hermiteSoftEdgeRankedObservation n s rnk),hUnscale]
  exact map_noncollidingOUChain_ascendingGrid_eq_withDensity _ r hr

end HalfSpaceKPZ.Polymer
