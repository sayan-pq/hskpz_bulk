import AggarwalHuang.FreeBridgeScaledRandomSource

/-!
# Actual source and path good events for Proposition 11.2

An observed path event and a source-uniform Dyson estimate are combined
on the constructed source and full-path coupling.  Source interval
membership holds throughout the resulting measurable good event.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem exists_freeOrderedBridge_randomSource_goodEvent {m : ℕ}
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) {τ : UnitTime}
    (hτ : 0 < (τ : ℝ)) (hτ' : (τ : ℝ) < 1) {scale a b : ℝ} (hScale : 0 < scale)
    (hX : ∀ i,scale*x i ∈ Icc a b) (hY : ∀ i,scale*y i ∈ Icc a b)
    {P : Set (Block m)} (hP : MeasurableSet P) {εpath εrank : ℝ≥0∞}
    (hPath : freeOrderedBridgeMeasure x y Pᶜ ≤ εpath)
    {E : Set (closedChamber (m+1) × (Fin (m+1) → ℝ))} (hE : MeasurableSet E)
    (hRank : ∀ v : closedChamber (m+1),(∀ i,v.val i ∈ Icc a b) →
      dysonMotionMeasure (scale^2*((τ:ℝ)*(1-(τ:ℝ)))) v (Prod.mk v ⁻¹' E) ≤ εrank) :
    ∃ (Q : ProbabilityMeasure (closedChamber (m+1) × Block m))
        (G : Set (closedChamber (m+1) × Block m)),
      MeasurableSet G ∧
      (Q : Measure (closedChamber (m+1) × Block m)).snd = freeOrderedBridgeMeasure x y ∧
      (∀ ω ∈ G,∀ i,dysonPathSource ω i ∈ Icc a b) ∧
      (∀ ω ∈ G,ω.2 ∈ P) ∧
      (∀ ω ∈ G,(ω.1,scaledBridgeIncreasingSnapshot scale τ ω.2) ∉ E) ∧
      (Q : Measure (closedChamber (m+1) × Block m)) Gᶜ ≤ εpath+εrank := by
  obtain ⟨R,C,Q,hC,hSupport,hInterval,hLeft,hRight,hQCompact,hQInterval,hJoint⟩ :=
    exists_freeOrderedBridge_scaledSnapshot_randomSource_coupling hx hy hτ hτ' hScale hX hY
  let F (ω : closedChamber (m+1) × Block m) :=
    (ω.1,scaledBridgeIncreasingSnapshot scale τ ω.2)
  have hF : Measurable F := measurable_fst.prodMk
    ((continuous_scaledBridgeIncreasingSnapshot scale τ).measurable.comp measurable_snd)
  let S := {ω : closedChamber (m+1) × Block m | ∀ i,dysonPathSource ω i ∈ Icc a b}
  have hS : MeasurableSet S := by
    change MeasurableSet {ω : closedChamber (m+1) × Block m | ∀ i,dysonPathSource ω i ∈ Icc a b}
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    exact isClosed_Icc.measurableSet.preimage
      ((measurable_pi_apply i).comp (measurable_dysonPathSource (m+1) m))
  let G := S ∩ Prod.snd ⁻¹' P ∩ (F ⁻¹' E)ᶜ
  have hG : MeasurableSet G := (hS.inter (hP.preimage measurable_snd)).inter (hE.preimage hF).compl
  have hBadRank : (Q : Measure (closedChamber (m+1) × Block m)) (F ⁻¹' E) ≤ εrank := by
    exact dysonMixturePathLift_badEvent_le
      (mul_pos (sq_pos_of_pos hScale) (mul_pos hτ (sub_pos.mpr hτ'))) R Q
      (scaledBridgeIncreasingSnapshot scale τ) (continuous_scaledBridgeIncreasingSnapshot scale τ).measurable
      hJoint hE (hInterval.mono fun v hv => hRank v hv)
  have hBadPath : (Q : Measure (closedChamber (m+1) × Block m)) (Prod.snd ⁻¹' P)ᶜ ≤ εpath := by
    rw [←preimage_compl,←Measure.map_apply measurable_snd hP.compl]
    change (Q : Measure (closedChamber (m+1) × Block m)).snd Pᶜ ≤ εpath
    rwa [hRight]
  have hBadSub : ∀ᵐ ω ∂(Q : Measure (closedChamber (m+1) × Block m)),
      ω ∈ Gᶜ → ω ∈ (Prod.snd ⁻¹' P)ᶜ ∪ (F ⁻¹' E) := by
    exact hQInterval.mono fun ω hω hBad => by
      by_cases hPath : ω.2 ∈ P
      · right
        by_contra hRank
        exact hBad ⟨⟨hω,hPath⟩,hRank⟩
      · exact Or.inl hPath
  refine ⟨Q,G,hG,hRight,(fun ω hω => hω.1.1),(fun ω hω => hω.1.2),
    (fun ω hω => hω.2),?_⟩
  exact (measure_mono_ae hBadSub).trans
    ((measure_union_le _ _).trans (add_le_add hBadPath hBadRank))

end
end AggarwalHuang
