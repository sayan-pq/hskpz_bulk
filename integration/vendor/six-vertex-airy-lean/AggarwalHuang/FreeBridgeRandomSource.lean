import AggarwalHuang.DysonBridgeRandomSource
import AggarwalHuang.DysonMixturePathLift

/-!
# Actual compact random sources on the free-bridge probability space

Every interior free-bridge snapshot is an actual Dyson source mixture.
The source stays in a common interval containing both endpoint vectors.
Lifting the entire source--snapshot joint law puts this source together
with the complete path, rather than making a measurable selection from
the observed snapshot.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal ProbabilityTheory

noncomputable section

theorem exists_freeOrderedBridge_snapshot_randomSource {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) {τ : UnitTime}
    (hτ : 0 < (τ : ℝ)) (hτ' : (τ : ℝ) < 1) :
    ∃ (R : ProbabilityMeasure (closedChamber (m+1))) (C : Set (closedChamber (m+1))),
      IsCompact C ∧ (∀ᵐ a ∂(R : Measure (closedChamber (m+1))), a ∈ C) ∧
      (dysonSourceMixture (mul_pos hτ (sub_pos.mpr hτ')) R : Measure (Fin (m+1) → ℝ)) =
        (freeOrderedBridgeMeasure x y).map (bridgeIncreasingSnapshot τ) := by
  obtain ⟨R,C,hC,hSupport,hLaw⟩ := exists_compact_dysonBridge_randomSource hτ
    (sub_pos.mpr hτ') (blockReversedEndpoint x hx) (blockReversedEndpoint y hy)
  have hTime : (τ : ℝ)*(1-(τ : ℝ))/((τ : ℝ)+(1-(τ : ℝ))) = (τ : ℝ)*(1-(τ : ℝ)) := by
    rw [show (τ : ℝ)+(1-(τ : ℝ)) = 1 by ring,div_one]
  have hLaw' : (dysonSourceMixture (mul_pos hτ (sub_pos.mpr hτ')) R : Measure (Fin (m+1) → ℝ)) =
      dysonBridgeMarginalMeasure τ (1-(τ : ℝ)) (blockReversedEndpoint x hx) (blockReversedEndpoint y hy) := by
    simpa only [hTime,dysonBridgeMarginalLaw,ProbabilityMeasure.coe_mk] using
      congrArg (fun P : ProbabilityMeasure (Fin (m+1) → ℝ) => (P : Measure (Fin (m+1) → ℝ))) hLaw
  refine ⟨R,C,hC,hSupport,hLaw'.trans ?_⟩
  rw [freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hx hy]
  exact (freeBrownianBlockLaw_map_increasingSnapshot hx hy hτ hτ').symm

theorem exists_freeOrderedBridge_snapshot_randomSource_interval {m : ℕ}
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) {τ : UnitTime}
    (hτ : 0 < (τ : ℝ)) (hτ' : (τ : ℝ) < 1) {a b : ℝ}
    (hX : ∀ i,x i ∈ Icc a b) (hY : ∀ i,y i ∈ Icc a b) :
    ∃ (R : ProbabilityMeasure (closedChamber (m+1))) (C : Set (closedChamber (m+1))),
      IsCompact C ∧ (∀ᵐ v ∂(R : Measure (closedChamber (m+1))), v ∈ C) ∧
      (∀ᵐ v ∂(R : Measure (closedChamber (m+1))), ∀ i,v.val i ∈ Icc a b) ∧
      (dysonSourceMixture (mul_pos hτ (sub_pos.mpr hτ')) R : Measure (Fin (m+1) → ℝ)) =
        (freeOrderedBridgeMeasure x y).map (bridgeIncreasingSnapshot τ) := by
  obtain ⟨R,C,hC,hSupport,hInterval,hLaw⟩ := exists_compact_interval_dysonBridge_randomSource hτ
    (sub_pos.mpr hτ') (blockReversedEndpoint x hx) (blockReversedEndpoint y hy)
    (fun i => hX i.rev) (fun i => hY i.rev)
  have hTime : (τ : ℝ)*(1-(τ : ℝ))/((τ : ℝ)+(1-(τ : ℝ))) = (τ : ℝ)*(1-(τ : ℝ)) := by
    rw [show (τ : ℝ)+(1-(τ : ℝ)) = 1 by ring,div_one]
  have hLaw' : (dysonSourceMixture (mul_pos hτ (sub_pos.mpr hτ')) R : Measure (Fin (m+1) → ℝ)) =
      dysonBridgeMarginalMeasure τ (1-(τ : ℝ)) (blockReversedEndpoint x hx) (blockReversedEndpoint y hy) := by
    simpa only [hTime,dysonBridgeMarginalLaw,ProbabilityMeasure.coe_mk] using
      congrArg (fun P : ProbabilityMeasure (Fin (m+1) → ℝ) => (P : Measure (Fin (m+1) → ℝ))) hLaw
  refine ⟨R,C,hC,hSupport,hInterval,hLaw'.trans ?_⟩
  rw [freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hx hy]
  exact (freeBrownianBlockLaw_map_increasingSnapshot hx hy hτ hτ').symm

/-- This is a genuine joint source and full-path probability law.  Its
source--snapshot law is the actual Dyson transition from that source. -/
theorem exists_freeOrderedBridge_snapshot_randomSource_coupling {m : ℕ}
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) {τ : UnitTime}
    (hτ : 0 < (τ : ℝ)) (hτ' : (τ : ℝ) < 1) {a b : ℝ}
    (hX : ∀ i,x i ∈ Icc a b) (hY : ∀ i,y i ∈ Icc a b) :
    ∃ (R : ProbabilityMeasure (closedChamber (m+1))) (C : Set (closedChamber (m+1)))
        (Q : ProbabilityMeasure (closedChamber (m+1) × Block m)),
      IsCompact C ∧ (∀ᵐ v ∂(R : Measure (closedChamber (m+1))), v ∈ C) ∧
      (∀ᵐ v ∂(R : Measure (closedChamber (m+1))), ∀ i,v.val i ∈ Icc a b) ∧
      (dysonSourceMixture (mul_pos hτ (sub_pos.mpr hτ')) R : Measure (Fin (m+1) → ℝ)) =
        (freeOrderedBridgeMeasure x y).map (bridgeIncreasingSnapshot τ) ∧
      (Q : Measure (closedChamber (m+1) × Block m)).fst = (R : Measure (closedChamber (m+1))) ∧
      (Q : Measure (closedChamber (m+1) × Block m)).snd = freeOrderedBridgeMeasure x y ∧
      (∀ᵐ ω ∂(Q : Measure (closedChamber (m+1) × Block m)),ω.1 ∈ C) ∧
      (∀ᵐ ω ∂(Q : Measure (closedChamber (m+1) × Block m)),∀ i,dysonPathSource ω i ∈ Icc a b) ∧
      (Q : Measure (closedChamber (m+1) × Block m)).map
          (fun ω => (ω.1,bridgeIncreasingSnapshot τ ω.2)) =
        (dysonSourceJointLaw (mul_pos hτ (sub_pos.mpr hτ')) R :
          Measure (closedChamber (m+1) × (Fin (m+1) → ℝ))) := by
  obtain ⟨R,C,hC,hSupport,hInterval,hLaw⟩ :=
    exists_freeOrderedBridge_snapshot_randomSource_interval hx hy hτ hτ' hX hY
  obtain ⟨Q,hLeft,hRight,hJoint⟩ := exists_dysonMixture_freeBridge_observation_lift
    (mul_pos hτ (sub_pos.mpr hτ')) R hx hy (bridgeIncreasingSnapshot τ)
    (continuous_bridgeIncreasingSnapshot τ).measurable hLaw
  exact ⟨R,C,Q,hC,hSupport,hInterval,hLaw,hLeft,hRight,
    dysonMixturePathLift_ae_source Q R hLeft (fun v => v ∈ C) hSupport,
    dysonMixturePathLift_ae_source Q R hLeft (fun v => ∀ i,v.val i ∈ Icc a b) hInterval,hJoint⟩

end
end AggarwalHuang
