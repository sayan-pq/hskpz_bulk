module

public import HalfSpaceKPZ.Probability.BridgeSegmentDensity

/-! # Finite bridge densities conditioned on any finite list of cuts -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- Ordered observation dates in the segments before, between, and after
a finite list of distinguished cuts. -/
inductive BridgeDateGrid
  | last {n : ℕ} (dates : Fin n → ℝ)
  | cut {n : ℕ} (dates : Fin n → ℝ) (r : ℝ) (remaining : BridgeDateGrid)

namespace BridgeDateGrid

/-- The total number of observations, including the cuts. -/
@[expose] def size : BridgeDateGrid → ℕ
  | .last (n := n) _ => n
  | .cut (n := n) _ _ remaining => n+(remaining.size+1)

/-- The list of all observation dates with each cut inserted between
the adjacent groups of unmarked dates. -/
@[expose] def dates : (g : BridgeDateGrid) → Fin g.size → ℝ
  | .last τ => τ
  | .cut τ r remaining => Fin.append τ (Fin.cons (α := fun _ ↦ ℝ) r remaining.dates)

/-- The types of the locations of the cuts and of the intervening observations. -/
@[expose] def CutPositions : BridgeDateGrid → Type
  | .last _ => PUnit
  | .cut _ _ remaining => ℝ × remaining.CutPositions

/-- The segment observation positions, grouped by segment. -/
@[expose] def SegmentPositions : BridgeDateGrid → Type
  | .last (n := n) _ => Fin n → ℝ
  | .cut (n := n) _ _ remaining => (Fin n → ℝ) × remaining.SegmentPositions

/-- Interleave the cut locations with the observations in the segments. -/
@[expose] def joinPositions :
    (g : BridgeDateGrid) → g.CutPositions → g.SegmentPositions → Fin g.size → ℝ
  | .last _, _, z => z
  | .cut _ _ remaining, (u,v), (x,y) =>
    Fin.append x (Fin.cons (α := fun _ ↦ ℝ) u (remaining.joinPositions v y))

/-- All cuts and observations lie in strict chronological order. -/
@[expose] def Valid : BridgeDateGrid → ℝ → ℝ → Prop
  | .last τ, s, t => s < t ∧ StrictMono τ ∧ ∀ i, τ i ∈ Ioo s t
  | .cut τ r remaining, s, t =>
    s < r ∧ StrictMono τ ∧ (∀ i, τ i ∈ Ioo s r) ∧ remaining.Valid r t

theorem lt_of_valid {g : BridgeDateGrid} {s t : ℝ} (h : g.Valid s t) : s < t := by
  induction g generalizing s with
  | last => exact h.1
  | cut _ _ _ ih => exact h.1.trans (ih h.2.2.2)

/-- The unnormalized density of the cut locations alone. -/
@[expose] def cutChain (K : SpaceTime → SpaceTime → ℝ≥0∞) :
    (g : BridgeDateGrid) → SpaceTime → SpaceTime → g.CutPositions → ℝ≥0∞
  | .last _, a, b, _ => K a b
  | .cut _ r remaining, a, b, (u,v) => K a (u,r) * remaining.cutChain K (u,r) b v

/-- The product of the normalized observation densities in each segment
with all cut locations held fixed. -/
@[expose] def segmentDensity (K : SpaceTime → SpaceTime → ℝ≥0∞) :
    (g : BridgeDateGrid) → SpaceTime → SpaceTime → g.CutPositions → g.SegmentPositions → ℝ≥0∞
  | .last τ, a, b, _, z => inhomogeneousBridgeDensity K a b τ z
  | .cut τ r remaining, a, b, (u,v), (x,y) =>
    inhomogeneousBridgeDensity K a (u,r) τ x * remaining.segmentDensity K (u,r) b v y

/-- For any number of prescribed cuts, the joint observation density
factors into the cut-location density and the conditional segment densities. -/
theorem inhomogeneousBridgeDensity_eq_cut_mul_segments
    (K : SpaceTime → SpaceTime → ℝ≥0∞)
    (h0 : ∀ a b, a.2 < b.2 → K a b ≠ 0)
    (hTop : ∀ a b, a.2 < b.2 → K a b ≠ ⊤)
    (g : BridgeDateGrid) (a b : SpaceTime) (h : g.Valid a.2 b.2)
    (u : g.CutPositions) (z : g.SegmentPositions) :
    inhomogeneousBridgeDensity K a b g.dates (g.joinPositions u z) =
      (g.cutChain K a b u / K a b) * g.segmentDensity K a b u z := by
  induction g generalizing a with
  | last τ =>
    simp only [dates, joinPositions, cutChain, segmentDensity,
      ENNReal.div_self (h0 a b h.1) (hTop a b h.1), one_mul]
    rfl
  | cut τ r g ih =>
    rcases u with ⟨u,v⟩
    rcases z with ⟨x,y⟩
    have hrb : r < b.2 := lt_of_valid h.2.2.2
    have h₁ := inhomogeneousBridgeDensity_append_cut K a b r u τ g.dates x (g.joinPositions v y)
      (h0 a (u,r) h.1) (h0 (u,r) b hrb) (hTop a (u,r) h.1) (hTop (u,r) b hrb)
    simp only [dates, joinPositions, cutChain, segmentDensity, size]
    rw [h₁, ih (u,r) h.2.2.2 v y]
    change (K a (u,r) * K (u,r) b / K a b) *
      (inhomogeneousBridgeDensity K a (u,r) τ x *
        (g.cutChain K (u,r) b v / K (u,r) b * g.segmentDensity K (u,r) b v y)) = _
    rw [show (K a (u,r) * K (u,r) b / K a b) *
        (inhomogeneousBridgeDensity K a (u,r) τ x *
          (g.cutChain K (u,r) b v / K (u,r) b * g.segmentDensity K (u,r) b v y)) =
      (K (u,r) b * (K (u,r) b)⁻¹) *
        ((K a (u,r) * g.cutChain K (u,r) b v / K a b) *
          (inhomogeneousBridgeDensity K a (u,r) τ x *
            g.segmentDensity K (u,r) b v y)) by
      simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm],
      ENNReal.mul_inv_cancel (h0 (u,r) b hrb) (hTop (u,r) b hrb), one_mul]

instance instMeasurableSpaceCutPositions (g : BridgeDateGrid) :
    MeasurableSpace g.CutPositions :=
  match g with
  | .last _ => inferInstanceAs (MeasurableSpace PUnit)
  | .cut _ _ g =>
    let _ := instMeasurableSpaceCutPositions g
    inferInstanceAs (MeasurableSpace (ℝ × g.CutPositions))

instance instMeasurableSpaceSegmentPositions (g : BridgeDateGrid) :
    MeasurableSpace g.SegmentPositions :=
  match g with
  | .last (n := n) _ => inferInstanceAs (MeasurableSpace (Fin n → ℝ))
  | .cut (n := n) _ _ g =>
    let _ := instMeasurableSpaceSegmentPositions g
    inferInstanceAs (MeasurableSpace ((Fin n → ℝ) × g.SegmentPositions))

/-- The reference product Lebesgue measure of all cut positions. -/
@[expose] def cutVolume : (g : BridgeDateGrid) → Measure g.CutPositions
  | .last _ => Measure.dirac PUnit.unit
  | .cut _ _ g => volume.prod g.cutVolume

/-- The product Lebesgue measure of all intervening observation positions. -/
@[expose] def segmentVolume : (g : BridgeDateGrid) → Measure g.SegmentPositions
  | .last (n := n) _ => (volume : Measure (Fin n → ℝ))
  | .cut (n := n) _ _ g => (volume : Measure (Fin n → ℝ)).prod g.segmentVolume

instance (g : BridgeDateGrid) : SigmaFinite g.cutVolume := by
  induction g with
  | last => change SigmaFinite (Measure.dirac PUnit.unit); infer_instance
  | cut τ r g ih =>
    change SigmaFinite ((volume : Measure ℝ).prod g.cutVolume)
    infer_instance

instance (g : BridgeDateGrid) : SigmaFinite g.segmentVolume := by
  induction g with
  | @last n τ => change SigmaFinite (volume : Measure (Fin n → ℝ)); infer_instance
  | @cut n τ r g ih =>
    change SigmaFinite ((volume : Measure (Fin n → ℝ)).prod g.segmentVolume)
    infer_instance

@[expose] def groupCoordinates (A B C D : Type*)
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] :
    (A × B × C × D) ≃ᵐ (A × C) × (B × D) :=
  let e₁ : (B × C × D) ≃ᵐ (B × C) × D := MeasurableEquiv.prodAssoc.symm
  let e₂ : ((B × C) × D) ≃ᵐ (C × B) × D :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl D)
  let e₃ : ((C × B) × D) ≃ᵐ C × B × D := MeasurableEquiv.prodAssoc
  ((MeasurableEquiv.refl A).prodCongr (e₁.trans (e₂.trans e₃))).trans MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_groupCoordinates {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (η : Measure C) (ρ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite η] [SFinite ρ] :
    MeasurePreserving (groupCoordinates A B C D) (μ.prod (ν.prod (η.prod ρ)))
      ((μ.prod η).prod (ν.prod ρ)) :=
  ((measurePreserving_prodAssoc μ η (ν.prod ρ)).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id μ).prod
      ((measurePreserving_prodAssoc η ν ρ).comp
        ((Measure.measurePreserving_swap (μ := ν) (ν := η)).prod (MeasurePreserving.id ρ) |>.comp
          ((measurePreserving_prodAssoc ν η ρ).symm MeasurableEquiv.prodAssoc))))

/-- Split the finite observation vector into its cut locations and
the groups of intervening observations. -/
@[expose] def splitPositions :
    (g : BridgeDateGrid) → (Fin g.size → ℝ) ≃ᵐ (g.CutPositions × g.SegmentPositions)
  | .last _ => MeasurableEquiv.punitProd.symm
  | .cut (n := n) _ _ g => (bridgeCutCoordinates n g.size).trans
    (((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr g.splitPositions)).trans
      (groupCoordinates ℝ (Fin n → ℝ) g.CutPositions g.SegmentPositions))

theorem splitPositions_symm_apply (g : BridgeDateGrid)
    (u : g.CutPositions) (z : g.SegmentPositions) :
    g.splitPositions.symm (u,z) = g.joinPositions u z := by
  induction g with
  | last => rfl
  | cut τ r g ih =>
    rcases u with ⟨u,v⟩
    rcases z with ⟨x,y⟩
    change (bridgeCutCoordinates _ _).symm (u,x,g.splitPositions.symm (v,y)) = _
    rw [bridgeCutCoordinates_symm_apply, ih]
    rfl

theorem measurePreserving_splitPositions (g : BridgeDateGrid) :
    MeasurePreserving g.splitPositions volume (g.cutVolume.prod g.segmentVolume) := by
  induction g with
  | @last n τ =>
    change MeasurePreserving (fun z : Fin n → ℝ ↦ (PUnit.unit,z))
      volume ((Measure.dirac PUnit.unit).prod volume)
    exact ⟨measurable_const.prodMk measurable_id, (Measure.dirac_prod _).symm⟩
  | @cut n τ r g ih =>
    exact (measurePreserving_groupCoordinates (volume : Measure ℝ) (volume : Measure (Fin n → ℝ))
      g.cutVolume g.segmentVolume).comp (((MeasurePreserving.id (volume : Measure ℝ)).prod
        ((MeasurePreserving.id (volume : Measure (Fin n → ℝ))).prod ih)).comp
        (measurePreserving_bridgeCutCoordinates n g.size))

theorem measurable_cutChain {E : Type*} [MeasurableSpace E]
    (g : BridgeDateGrid) {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {a b : E → SpaceTime}
    (ha : Measurable a) (hb : Measurable b) {u : E → g.CutPositions} (hu : Measurable u) :
    Measurable (fun e ↦ g.cutChain K (a e) (b e) (u e)) := by
  induction g generalizing a b with
  | last =>
    exact hK.comp (ha.prodMk hb)
  | cut τ r g ih =>
    let c (e : E) : SpaceTime := ((u e).1,r)
    have hc : Measurable c := hu.fst.prodMk measurable_const
    exact (hK.comp (ha.prodMk hc)).mul (ih hc hb hu.snd)

theorem measurable_segmentDensity {E : Type*} [MeasurableSpace E]
    (g : BridgeDateGrid) {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {a b : E → SpaceTime}
    (ha : Measurable a) (hb : Measurable b) {u : E → g.CutPositions} (hu : Measurable u)
    {z : E → g.SegmentPositions} (hz : Measurable z) :
    Measurable (fun e ↦ g.segmentDensity K (a e) (b e) (u e) (z e)) := by
  induction g generalizing a b with
  | last τ =>
    exact (measurable_inhomogeneousBridgeDensity_endpoints hK ha hb τ).comp
      (measurable_id.prodMk hz)
  | cut τ r g ih =>
    let c (e : E) : SpaceTime := ((u e).1,r)
    have hc : Measurable c := hu.fst.prodMk measurable_const
    exact ((measurable_inhomogeneousBridgeDensity_endpoints hK ha hc τ).comp
      (measurable_id.prodMk hz.fst)).mul (ih hc hb hu.snd hz.snd)

/-- The conditional finite law of the observations grouped by segment. -/
@[expose] def segmentKernel (g : BridgeDateGrid) (K : SpaceTime → SpaceTime → ℝ≥0∞)
    (a b : SpaceTime) : Kernel g.CutPositions g.SegmentPositions :=
  (Kernel.const g.CutPositions g.segmentVolume).withDensity (g.segmentDensity K a b)

theorem segmentKernel_last_apply (K : SpaceTime → SpaceTime → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) {n : ℕ} (τ : Fin n → ℝ) (a b : SpaceTime)
    (u : (BridgeDateGrid.last τ).CutPositions) :
    (BridgeDateGrid.last τ).segmentKernel K a b u = inhomogeneousBridgeSkeletonLaw K a b τ := by
  have hm : Measurable (Function.uncurry ((BridgeDateGrid.last τ).segmentDensity K a b)) :=
    measurable_segmentDensity _ hK measurable_const measurable_const measurable_fst measurable_snd
  rw [segmentKernel, Kernel.withDensity_apply _ hm, Kernel.const_apply]
  rfl

/-- The conditional segment kernel factors as successive products of the
individual normalized segment laws. -/
theorem segmentKernel_cut_apply (K : SpaceTime → SpaceTime → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) {n : ℕ} (τ : Fin n → ℝ) (r : ℝ) (g : BridgeDateGrid)
    (a b : SpaceTime) (u : ℝ) (v : g.CutPositions) :
    (BridgeDateGrid.cut τ r g).segmentKernel K a b (u,v) =
      (inhomogeneousBridgeSkeletonLaw K a (u,r) τ).prod (g.segmentKernel K (u,r) b v) := by
  have hm (g : BridgeDateGrid) (a b : SpaceTime) : Measurable
      (Function.uncurry (g.segmentDensity K a b)) :=
    measurable_segmentDensity g hK measurable_const measurable_const measurable_fst measurable_snd
  have hEval (g : BridgeDateGrid) (a b : SpaceTime) (p : g.CutPositions) :
      g.segmentKernel K a b p = g.segmentVolume.withDensity (g.segmentDensity K a b p) := by
    rw [segmentKernel, Kernel.withDensity_apply _ (hm _ _ _), Kernel.const_apply]
  rw [hEval g (u,r) b v]
  refine (hEval (.cut τ r g) a b (u,v)).trans ?_
  have h₁ := measurable_inhomogeneousBridgeDensity_section hK a (u,r) τ
  have h₂ : Measurable (g.segmentDensity K (u,r) b v) :=
    (hm g (u,r) b).comp (measurable_const.prodMk measurable_id)
  exact (prod_withDensity h₁ h₂).symm

theorem isMarkovKernel_segmentKernel (g : BridgeDateGrid) (K : SpaceTime → SpaceTime → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (hC : ComposesInSpace K)
    (h0 : ∀ a b, a.2 < b.2 → K a b ≠ 0)
    (hTop : ∀ a b, a.2 < b.2 → K a b ≠ ⊤)
    (a b : SpaceTime) (h : g.Valid a.2 b.2) : IsMarkovKernel (g.segmentKernel K a b) := by
  induction g generalizing a with
  | last τ =>
    refine ⟨fun _ ↦ ?_⟩
    have hm : Measurable (Function.uncurry ((BridgeDateGrid.last τ).segmentDensity K a b)) :=
      measurable_segmentDensity _ hK measurable_const measurable_const measurable_fst measurable_snd
    rw [segmentKernel, Kernel.withDensity_apply _ hm, Kernel.const_apply]
    change IsProbabilityMeasure (inhomogeneousBridgeSkeletonLaw K a b τ)
    exact isProbabilityMeasure_inhomogeneousBridgeSkeletonLaw hC hK a b τ h.2.1 h.2.2
      (h0 a b h.1) (hTop a b h.1)
  | cut τ r g ih =>
    refine ⟨?_⟩
    intro p
    rcases p with ⟨u,v⟩
    rw [segmentKernel_cut_apply K hK]
    let _ := isProbabilityMeasure_inhomogeneousBridgeSkeletonLaw hC hK a (u,r) τ h.2.1 h.2.2.1
      (h0 a (u,r) h.1) (hTop a (u,r) h.1)
    let _ := ih (u,r) h.2.2.2
    let _ : IsProbabilityMeasure (g.segmentKernel K (u,r) b v) := inferInstance
    exact Measure.prod.instIsProbabilityMeasure _ _

/-- The finite bridge law, with its coordinates split into marked cuts and
segment observations, is the cut-location measure composed with the
independent conditional segment kernel. -/
theorem map_skeletonLaw_splitPositions
    (g : BridgeDateGrid) (K : SpaceTime → SpaceTime → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (hC : ComposesInSpace K)
    (h0 : ∀ a b, a.2 < b.2 → K a b ≠ 0)
    (hTop : ∀ a b, a.2 < b.2 → K a b ≠ ⊤)
    (a b : SpaceTime) (h : g.Valid a.2 b.2) :
    (inhomogeneousBridgeSkeletonLaw K a b g.dates).map g.splitPositions =
      (g.cutVolume.withDensity (fun u ↦ g.cutChain K a b u / K a b)) ⊗ₘ g.segmentKernel K a b := by
  let E := g.splitPositions
  let f := inhomogeneousBridgeDensity K a b g.dates
  have hMap : ((volume : Measure (Fin g.size → ℝ)).withDensity f).map E =
      (g.cutVolume.prod g.segmentVolume).withDensity (f ∘ E.symm) := by
    have hE := (measurePreserving_splitPositions g).symm E
    ext A hA
    rw [Measure.map_apply E.measurable hA, withDensity_apply _ (hA.preimage E.measurable),
      withDensity_apply _ hA, ← lintegral_indicator (hA.preimage E.measurable), ← lintegral_indicator hA,
      ← hE.lintegral_comp_emb E.symm.measurableEmbedding ((E ⁻¹' A).indicator f)]
    apply lintegral_congr
    intro q
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq, indicator_of_mem (show E.symm q ∈ E ⁻¹' A by simpa)]
      rfl
    · rw [indicator_of_notMem hq, indicator_of_notMem (show E.symm q ∉ E ⁻¹' A by simpa)]
  change ((volume : Measure (Fin g.size → ℝ)).withDensity f).map E = _
  let _ := isMarkovKernel_segmentKernel g K hK hC h0 hTop a b h
  have hmCut : Measurable (fun u ↦ g.cutChain K a b u / K a b) :=
    (measurable_cutChain g hK measurable_const measurable_const measurable_id).div_const _
  have hmSeg : Measurable (Function.uncurry (g.segmentDensity K a b)) :=
    measurable_segmentDensity g hK measurable_const measurable_const measurable_fst measurable_snd
  let _ : IsSFiniteKernel ((Kernel.const g.CutPositions g.segmentVolume).withDensity
      (g.segmentDensity K a b)) := by
    change IsSFiniteKernel (g.segmentKernel K a b)
    infer_instance
  rw [hMap, segmentKernel, Measure.withDensity_compProd_withDensity hmCut hmSeg, Measure.compProd_const]
  congr 1
  funext q
  change inhomogeneousBridgeDensity K a b g.dates (g.splitPositions.symm q) = _
  rw [splitPositions_symm_apply]
  exact inhomogeneousBridgeDensity_eq_cut_mul_segments K h0 hTop g a b h q.1 q.2

end BridgeDateGrid

end HalfSpaceKPZ
