import AggarwalHuang.FreeBridgeRandomSource
import AggarwalHuang.DysonSourceMixtureScale

/-!
# The exact source coupling after bridge height normalization

The source interval is stated in the normalized height coordinates.
The full bridge path retains its original law, and its normalized
snapshot is coupled to the constructed Dyson source joint law.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble

noncomputable section

theorem exists_freeOrderedBridge_scaledSnapshot_randomSource_interval {m : ℕ}
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) {τ : UnitTime}
    (hτ : 0 < (τ : ℝ)) (hτ' : (τ : ℝ) < 1) {scale a b : ℝ} (hScale : 0 < scale)
    (hX : ∀ i,scale*x i ∈ Icc a b) (hY : ∀ i,scale*y i ∈ Icc a b) :
    ∃ (R : ProbabilityMeasure (closedChamber (m+1))) (C : Set (closedChamber (m+1))),
      IsCompact C ∧ (∀ᵐ v ∂(R : Measure (closedChamber (m+1))),v ∈ C) ∧
      (∀ᵐ v ∂(R : Measure (closedChamber (m+1))),∀ i,v.val i ∈ Icc a b) ∧
      (dysonSourceMixture (mul_pos (sq_pos_of_pos hScale) (mul_pos hτ (sub_pos.mpr hτ'))) R :
        Measure (Fin (m+1) → ℝ)) =
        (freeOrderedBridgeMeasure x y).map (scaledBridgeIncreasingSnapshot scale τ) := by
  have hX' (i : Fin (m+1)) : x i ∈ Icc (a/scale) (b/scale) :=
    ⟨(div_le_iff₀ hScale).mpr (by simpa only [mul_comm] using (hX i).1),
      (le_div_iff₀ hScale).mpr (by simpa only [mul_comm] using (hX i).2)⟩
  have hY' (i : Fin (m+1)) : y i ∈ Icc (a/scale) (b/scale) :=
    ⟨(div_le_iff₀ hScale).mpr (by simpa only [mul_comm] using (hY i).1),
      (le_div_iff₀ hScale).mpr (by simpa only [mul_comm] using (hY i).2)⟩
  obtain ⟨R₀,C₀,hC₀,hSupport,hInterval,hLaw⟩ :=
    exists_freeOrderedBridge_snapshot_randomSource_interval hx hy hτ hτ' hX' hY'
  let R := R₀.map (scaleChamberPoint scale hScale.le)
  obtain ⟨C,hC,hCompact⟩ := exists_compact_scaledChamberSource_support hScale R₀ hC₀ hSupport
  have hScaled := ae_scaleChamberSource_mem_Icc hScale R₀ hInterval
  have hInterval' : ∀ᵐ v ∂(R : Measure (closedChamber (m+1))),∀ i,v.val i ∈ Icc a b := by
    simpa only [mul_div_cancel₀ _ hScale.ne'] using hScaled
  refine ⟨R,C,hC,hCompact,hInterval',?_⟩
  have hScaleLaw := congrArg
    (fun P : ProbabilityMeasure (Fin (m+1) → ℝ) => (P : Measure (Fin (m+1) → ℝ)))
      (dysonSourceMixture_map_mul hScale (mul_pos hτ (sub_pos.mpr hτ')) R₀)
  have hS : Measurable (fun z : Fin (m+1) → ℝ => fun i => scale*z i) :=
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  change ((dysonSourceMixture (mul_pos hτ (sub_pos.mpr hτ')) R₀ : Measure (Fin (m+1) → ℝ)).map
    (fun z i => scale*z i)) =
    (dysonSourceMixture (mul_pos (sq_pos_of_pos hScale) (mul_pos hτ (sub_pos.mpr hτ'))) R :
      Measure (Fin (m+1) → ℝ)) at hScaleLaw
  rw [←hScaleLaw,hLaw,Measure.map_map hS (continuous_bridgeIncreasingSnapshot τ).measurable]
  rfl

theorem exists_freeOrderedBridge_scaledSnapshot_randomSource_coupling {m : ℕ}
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) {τ : UnitTime}
    (hτ : 0 < (τ : ℝ)) (hτ' : (τ : ℝ) < 1) {scale a b : ℝ} (hScale : 0 < scale)
    (hX : ∀ i,scale*x i ∈ Icc a b) (hY : ∀ i,scale*y i ∈ Icc a b) :
    ∃ (R : ProbabilityMeasure (closedChamber (m+1))) (C : Set (closedChamber (m+1)))
        (Q : ProbabilityMeasure (closedChamber (m+1) × Block m)),
      IsCompact C ∧ (∀ᵐ v ∂(R : Measure (closedChamber (m+1))),v ∈ C) ∧
      (∀ᵐ v ∂(R : Measure (closedChamber (m+1))),∀ i,v.val i ∈ Icc a b) ∧
      (Q : Measure (closedChamber (m+1) × Block m)).fst = (R : Measure (closedChamber (m+1))) ∧
      (Q : Measure (closedChamber (m+1) × Block m)).snd = freeOrderedBridgeMeasure x y ∧
      (∀ᵐ ω ∂(Q : Measure (closedChamber (m+1) × Block m)),ω.1 ∈ C) ∧
      (∀ᵐ ω ∂(Q : Measure (closedChamber (m+1) × Block m)),∀ i,dysonPathSource ω i ∈ Icc a b) ∧
      (Q : Measure (closedChamber (m+1) × Block m)).map
          (fun ω => (ω.1,scaledBridgeIncreasingSnapshot scale τ ω.2)) =
        (dysonSourceJointLaw (mul_pos (sq_pos_of_pos hScale) (mul_pos hτ (sub_pos.mpr hτ'))) R :
          Measure (closedChamber (m+1) × (Fin (m+1) → ℝ))) := by
  obtain ⟨R,C,hC,hSupport,hInterval,hLaw⟩ :=
    exists_freeOrderedBridge_scaledSnapshot_randomSource_interval hx hy hτ hτ' hScale hX hY
  obtain ⟨Q,hLeft,hRight,hJoint⟩ := exists_dysonMixture_freeBridge_observation_lift
    (mul_pos (sq_pos_of_pos hScale) (mul_pos hτ (sub_pos.mpr hτ'))) R hx hy
    (scaledBridgeIncreasingSnapshot scale τ) (continuous_scaledBridgeIncreasingSnapshot scale τ).measurable hLaw
  exact ⟨R,C,Q,hC,hSupport,hInterval,hLeft,hRight,
    dysonMixturePathLift_ae_source Q R hLeft (fun v => v ∈ C) hSupport,
    dysonMixturePathLift_ae_source Q R hLeft (fun v => ∀ i,v.val i ∈ Icc a b) hInterval,hJoint⟩

end
end AggarwalHuang
