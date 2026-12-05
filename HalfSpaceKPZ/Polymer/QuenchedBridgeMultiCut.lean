module

public import HalfSpaceKPZ.Polymer.QuenchedBridgeOneCut
public import HalfSpaceKPZ.Probability.MultiCutBridgeProjective

/-! # Conditional independence of continuous bridge segments at finitely many cuts -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.BridgeTimeGrid

/-- Every segment has a countable dense collection of observations in its interior. -/
@[expose] def HasDenseSamples : {s t : ℝ} → BridgeTimeGrid s t → Prop
  | _, _, .last _ S => S.Countable ∧ Dense S
  | _, _, .cut _ S g => S.Countable ∧ Dense S ∧ g.HasDenseSamples

theorem countable_finiteSamples {s t : ℝ} (g : BridgeTimeGrid s t) (h : g.HasDenseSamples) :
    Countable g.FiniteSamples := by
  induction g with
  | last hst S =>
    let _ : Countable S := h.1.to_subtype
    change Countable (Finset S)
    infer_instance
  | cut r S g ih =>
    let _ : Countable S := h.1.to_subtype
    let _ : Countable g.FiniteSamples := ih h.2.2
    change Countable (Finset S × g.FiniteSamples)
    infer_instance

/-- The continuous paths in each of the intervals between the fixed cuts. -/
@[expose, reducible] def ContinuousSegments : {s t : ℝ} → BridgeTimeGrid s t → Type
  | s, t, .last .. => C(Icc s t, ℝ)
  | s, _, .cut r _ g => C(Icc s r.val, ℝ) × g.ContinuousSegments

instance {s t : ℝ} (g : BridgeTimeGrid s t) : MeasurableSpace g.ContinuousSegments :=
  match g with
  | .last .. => inferInstanceAs (MeasurableSpace C(Icc s t, ℝ))
  | .cut r _ g =>
    let _ := instMeasurableSpaceContinuousSegments g
    inferInstanceAs (MeasurableSpace (C(Icc s r.val, ℝ) × g.ContinuousSegments))

/-- Evaluate the cuts and restrict the continuous path to all intervening segments. -/
@[expose] def readPath : {s t : ℝ} → (g : BridgeTimeGrid s t) → C(Icc s t, ℝ) →
    g.Cuts × g.ContinuousSegments
  | _, _, .last .. => fun f ↦ (PUnit.unit,f)
  | _, _, .cut r _ g => fun f ↦
    let right := g.readPath (bridgePathRestrict (Icc_subset_Icc_left r.property.1.le) f)
    ((f (bridgeInteriorTime r),right.1),bridgePathRestrict (Icc_subset_Icc_right r.property.2.le) f,right.2)

private theorem measurable_restriction {s t a b : ℝ} (h : Icc s t ⊆ Icc a b) :
    Measurable (bridgePathRestrict h) :=
  ContinuousMap.measurable_iff_eval.mpr fun x ↦ ContinuousMap.measurable_eval (inclusion h x)

theorem measurable_readPath {s t : ℝ} (g : BridgeTimeGrid s t) : Measurable g.readPath := by
  induction g with
  | last => exact measurable_const.prodMk measurable_id
  | cut r S g ih =>
    have hr := ih.comp (measurable_restriction (Icc_subset_Icc_left r.property.1.le))
    exact ((ContinuousMap.measurable_eval (bridgeInteriorTime r)).prodMk hr.fst).prodMk
      ((measurable_restriction (Icc_subset_Icc_right r.property.2.le)).prodMk hr.snd)

/-- Evaluate each continuous segment at the chosen dates. -/
@[expose] def encodeSegments : {s t : ℝ} → (g : BridgeTimeGrid s t) → g.ContinuousSegments → g.RawSegments
  | _, _, .last _ S => bridgeSampleValues S
  | _, _, .cut _ S g => fun p ↦ (bridgeSampleValues S p.1,g.encodeSegments p.2)

private theorem measurable_samples {s t : ℝ} (S : Set (Ioo s t)) :
    Measurable (bridgeSampleValues S) := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _

theorem measurable_encodeSegments {s t : ℝ} (g : BridgeTimeGrid s t) : Measurable g.encodeSegments := by
  induction g with
  | last hst S => exact measurable_samples S
  | cut r S g ih =>
    exact ((measurable_samples S).comp measurable_fst).prodMk (ih.comp measurable_snd)

theorem measurableEmbedding_encodeSegments {s t : ℝ} (g : BridgeTimeGrid s t)
    (h : g.HasDenseSamples) : MeasurableEmbedding g.encodeSegments := by
  induction g with
  | last hst S => exact measurableEmbedding_bridgeSampleValues hst h.1 h.2
  | cut r S g ih =>
    exact (measurableEmbedding_bridgeSampleValues r.property.1 h.1 h.2.1).prodMap (ih h.2.2)

/-- Decode each segment separately from its dense coordinates. -/
@[expose] def decodeSegments : {s t : ℝ} → (g : BridgeTimeGrid s t) → g.HasDenseSamples →
    g.RawSegments → g.ContinuousSegments
  | _, _, .last hst _S => fun h ↦
      (measurableEmbedding_bridgeSampleValues hst h.1 h.2).invFun
  | _, _, .cut r _S g => fun h z ↦
      ((measurableEmbedding_bridgeSampleValues r.property.1 h.1 h.2.1).invFun z.1,
        g.decodeSegments h.2.2 z.2)

theorem measurable_decodeSegments {s t : ℝ} (g : BridgeTimeGrid s t) (h : g.HasDenseSamples) :
    Measurable (g.decodeSegments h) := by
  induction g with
  | last hst S => exact (measurableEmbedding_bridgeSampleValues hst h.1 h.2).measurable_invFun
  | cut r S g ih =>
    exact ((measurableEmbedding_bridgeSampleValues r.property.1 h.1 h.2.1).measurable_invFun.comp
      measurable_fst).prodMk ((ih h.2.2).comp measurable_snd)

theorem decodeSegments_leftInverse {s t : ℝ} (g : BridgeTimeGrid s t) (h : g.HasDenseSamples) :
    Function.LeftInverse (g.decodeSegments h) g.encodeSegments := by
  induction g with
  | last hst S => exact (measurableEmbedding_bridgeSampleValues hst h.1 h.2).leftInverse_invFun
  | cut r S g ih =>
    intro x
    exact Prod.ext ((measurableEmbedding_bridgeSampleValues r.property.1 h.1 h.2.1).leftInverse_invFun _)
      (ih h.2.2 x.2)

/-- Conditional independence of the continuous segments with their
quenched bridge finite laws on the respective dense sample sets. -/
@[expose] def HasContinuousSegmentLaws (K : SpaceTime → SpaceTime → ℝ≥0∞) :
    {s t : ℝ} → (g : BridgeTimeGrid s t) → SpaceTime → SpaceTime → g.Cuts → Measure g.ContinuousSegments → Prop
  | _, _, .last _ S => fun a b _ μ ↦
      IsProjectiveLimit (μ.map (bridgeSampleValues S))
        (inhomogeneousBridgeFiniteLaw K a b (fun i : S ↦ i.val.val))
  | s, _, .cut r S g => fun a b (p : ℝ × g.Cuts) μ ↦
      ∃ L : Measure C(Icc s r.val, ℝ), ∃ R : Measure g.ContinuousSegments,
        IsProbabilityMeasure L ∧ IsProbabilityMeasure R ∧ μ = L.prod R ∧
          IsProjectiveLimit (L.map (bridgeSampleValues S))
            (inhomogeneousBridgeFiniteLaw K a (p.1,r.val) (fun i : S ↦ i.val.val)) ∧
          g.HasContinuousSegmentLaws K (p.1,r.val) b p.2 R

theorem hasContinuousSegmentLaws_map_decodeSegments {s t : ℝ} (g : BridgeTimeGrid s t)
    (h : g.HasDenseSamples) (K : SpaceTime → SpaceTime → ℝ≥0∞) (a b : SpaceTime)
    (u : g.Cuts) (μ : Measure g.RawSegments)
    (hμ : g.HasSegmentLaws K a b u μ) (hs : ∀ᵐ x ∂μ, x ∈ range g.encodeSegments) :
    g.HasContinuousSegmentLaws K a b u (μ.map (g.decodeSegments h)) := by
  induction g generalizing a with
  | last hst S =>
    change IsProjectiveLimit ((μ.map ((measurableEmbedding_bridgeSampleValues hst h.1 h.2).invFun)).map
      (bridgeSampleValues S)) _
    let E := measurableEmbedding_bridgeSampleValues hst h.1 h.2
    rw [Measure.map_map E.measurable E.measurable_invFun]
    have hEq : ((bridgeSampleValues S) ∘ E.invFun) =ᵐ[μ] id := by
      filter_upwards [hs] with x hx
      obtain ⟨p,rfl⟩ := hx
      exact congrArg (bridgeSampleValues S) (E.leftInverse_invFun p)
    rw [Measure.map_congr hEq, Measure.map_id]
    exact hμ
  | cut r S g ih =>
    rcases u with ⟨u,v⟩
    rcases hμ with ⟨L,R,hL,hR,rfl,hPL,hPR⟩
    let _ := hL
    let _ := hR
    let E := measurableEmbedding_bridgeSampleValues r.property.1 h.1 h.2.1
    have hL' : ∀ᵐ z ∂L, z ∈ range (bridgeSampleValues S) := by
      have he : ∀ᵐ p ∂L.prod R, p.1 ∈ range (bridgeSampleValues S) := hs.mono fun p hp ↦ by
        obtain ⟨f,rfl⟩ := hp
        exact mem_range_self f.1
      have hMap := (ae_map_iff measurable_fst.aemeasurable E.measurableSet_range).mpr he
      rwa [Measure.map_fst_prod, measure_univ, one_smul] at hMap
    have hR' : ∀ᵐ z ∂R, z ∈ range g.encodeSegments := by
      have he : ∀ᵐ p ∂L.prod R, p.2 ∈ range g.encodeSegments := hs.mono fun p hp ↦ by
        obtain ⟨f,rfl⟩ := hp
        exact mem_range_self f.2
      have hMap := (ae_map_iff measurable_snd.aemeasurable
        (g.measurableEmbedding_encodeSegments h.2.2).measurableSet_range).mpr he
      rwa [Measure.map_snd_prod, measure_univ, one_smul] at hMap
    have hQ : ((L.map E.invFun).map (bridgeSampleValues S)) = L := by
      rw [Measure.map_map E.measurable E.measurable_invFun]
      have hEq : ((bridgeSampleValues S) ∘ E.invFun) =ᵐ[L] id := by
        filter_upwards [hL'] with x hx
        obtain ⟨p,rfl⟩ := hx
        exact congrArg (bridgeSampleValues S) (E.leftInverse_invFun p)
      rw [Measure.map_congr hEq, Measure.map_id]
    refine ⟨L.map E.invFun,R.map (g.decodeSegments h.2.2),
      (Measure.isProbabilityMeasure_map_iff E.measurable_invFun.aemeasurable).mpr hL,
      (Measure.isProbabilityMeasure_map_iff (g.measurable_decodeSegments h.2.2).aemeasurable).mpr hR,
      (Measure.map_prod_map _ _ E.measurable_invFun (g.measurable_decodeSegments h.2.2)).symm,
      ?_,ih h.2.2 (u,r.val) v R hPR hR'⟩
    rwa [hQ]

private theorem dates_between {s t : ℝ} (g : BridgeDateGrid) (h : g.Valid s t) :
    ∀ i, g.dates i ∈ Ioo s t := by
  induction g generalizing s with
  | last τ => exact h.2.2
  | cut τ r g ih =>
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa only [BridgeDateGrid.dates, Fin.append_left] using
        (show τ j ∈ Ioo s t from ⟨(h.2.2.1 j).1,(h.2.2.1 j).2.trans (g.lt_of_valid h.2.2.2)⟩)
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simpa only [BridgeDateGrid.dates, Fin.append_right, Fin.cons_zero] using
          (show r ∈ Ioo s t from ⟨h.1,g.lt_of_valid h.2.2.2⟩)
      · simpa only [BridgeDateGrid.dates, Fin.append_right, Fin.cons_succ] using
          (show g.dates k ∈ Ioo s t from ⟨h.1.trans (ih h.2.2.2 k).1,(ih h.2.2.2 k).2⟩)

private theorem strictMono_dates {s t : ℝ} (g : BridgeDateGrid) (h : g.Valid s t) :
    StrictMono g.dates := by
  induction g generalizing s with
  | last τ => exact h.2.1
  | cut τ r g ih =>
    exact strictMono_append_of_lt _ _ h.2.1
      (Fin.strictMono_cons.mpr ⟨fun j ↦ (dates_between g h.2.2.2 j).1,ih h.2.2.2⟩)
      (fun i j ↦ Fin.cases (h.2.2.1 i).2
        (fun k ↦ (h.2.2.1 i).2.trans (dates_between g h.2.2.2 k).1) j)

private def interiorDates {s t : ℝ} (g : BridgeTimeGrid s t) (j : g.FiniteSamples)
    (i : Fin (g.finiteGrid j).size) : Ioo s t :=
  ⟨(g.finiteGrid j).dates i, dates_between (g.finiteGrid j) (g.valid_finiteGrid j) i⟩

private theorem sample_readPath_eq_split {s t : ℝ} (g : BridgeTimeGrid s t) (j : g.FiniteSamples)
    (f : C(Icc s t, ℝ)) :
    (g.finiteCutEquiv j (g.readPath f).1,g.finiteValues j (g.encodeSegments (g.readPath f).2)) =
      (g.finiteGrid j).splitPositions (fun i ↦ f (bridgeInteriorTime (g.interiorDates j i))) := by
  induction g with
  | last hst S =>
    rfl
  | cut r S g ih =>
    rcases j with ⟨L,R⟩
    let right := bridgePathRestrict (Icc_subset_Icc_left r.property.1.le) f
    let x (i : Fin L.card) := f (bridgeInteriorTime ⟨(L.orderIsoOfFin rfl i).val.val.val,
      (L.orderIsoOfFin rfl i).val.val.property.1,
      (L.orderIsoOfFin rfl i).val.val.property.2.trans r.property.2⟩)
    let y (i : Fin (g.finiteGrid R).size) := right (bridgeInteriorTime (g.interiorDates R i))
    have hObs :
        (fun i ↦ f (bridgeInteriorTime ((BridgeTimeGrid.cut r S g).interiorDates (L,R) i))) =
          Fin.append x (Fin.cons (α := fun _ ↦ ℝ) (f (bridgeInteriorTime r)) y) := by
      funext i
      refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
      · simp [x,interiorDates,BridgeDateGrid.dates,bridgeInteriorTime]
      · refine Fin.cases ?_ (fun k ↦ ?_) k
        · simp [interiorDates,BridgeDateGrid.dates,bridgeInteriorTime]
        · simp [y,right,interiorDates,BridgeDateGrid.dates,bridgePathRestrict,bridgeInteriorTime,inclusion]
    rw [hObs]
    change _ = (bridgeCutCoordinates L.card (g.finiteGrid R).size |>.trans _)
      (Fin.append x (Fin.cons (α := fun _ ↦ ℝ) (f (bridgeInteriorTime r)) y))
    have hCut :
        bridgeCutCoordinates L.card (g.finiteGrid R).size
          (Fin.append x (Fin.cons (α := fun _ ↦ ℝ) (f (bridgeInteriorTime r)) y)) =
          (f (bridgeInteriorTime r),x,y) := by
      calc
        _ = bridgeCutCoordinates L.card (g.finiteGrid R).size
            ((bridgeCutCoordinates L.card (g.finiteGrid R).size).symm (f (bridgeInteriorTime r),x,y)) :=
          congrArg (bridgeCutCoordinates L.card (g.finiteGrid R).size)
            (bridgeCutCoordinates_symm_apply (f (bridgeInteriorTime r),x,y)).symm
        _ = _ := MeasurableEquiv.apply_symm_apply _ _
    change _ = (BridgeDateGrid.groupCoordinates ℝ (Fin L.card → ℝ) (g.finiteGrid R).CutPositions
      (g.finiteGrid R).SegmentPositions)
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.refl (Fin L.card → ℝ)).prodCongr (g.finiteGrid R).splitPositions)
          (bridgeCutCoordinates L.card (g.finiteGrid R).size
            (Fin.append x (Fin.cons (α := fun _ ↦ ℝ) (f (bridgeInteriorTime r)) y))))
    rw [hCut]
    change ((f (bridgeInteriorTime r),g.finiteCutEquiv R (g.readPath right).1),
      x,g.finiteValues R (g.encodeSegments (g.readPath right).2)) =
      ((f (bridgeInteriorTime r),((g.finiteGrid R).splitPositions y).1),
        x,((g.finiteGrid R).splitPositions y).2)
    rw [show g.finiteCutEquiv R (g.readPath right).1 = ((g.finiteGrid R).splitPositions y).1
        from congrArg Prod.fst (ih R right),
      show g.finiteValues R (g.encodeSegments (g.readPath right).2) =
        ((g.finiteGrid R).splitPositions y).2 from congrArg Prod.snd (ih R right)]

/-- Conditional on any finite list of interior positions, the full-space
polymer bridge has independent continuous segment laws. Their bridge
marginals are identified on the chosen countable dense date sets. -/
theorem ae_quenchedBridge_multiCut_decomposition
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel)) (a b : SpaceTime)
    (g : BridgeTimeGrid a.2 b.2) (hd : g.HasDenseSamples)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ)) [IsMarkovKernel P]
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw Z ω a b (Subtype.val ∘ τ)) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      let K := quenchedSpaceTimeKernel Z ω
      let M := g.cutVolume.withDensity (fun u ↦ g.cutChain K a b u / K a b)
      ∃ Q : Kernel g.Cuts g.ContinuousSegments, IsMarkovKernel Q ∧
        (P ω).map g.readPath = M ⊗ₘ Q ∧
        ∀ᵐ u ∂M, g.HasContinuousSegmentLaws K a b u (Q u) := by
  let _ := g.countable_finiteSamples hd
  let read (f : C(Icc a.2 b.2, ℝ)) := ((g.readPath f).1,g.encodeSegments (g.readPath f).2)
  have hRead : Measurable read :=
    (g.measurable_readPath.fst).prodMk (g.measurable_encodeSegments.comp g.measurable_readPath.snd)
  have hFDD (j : g.FiniteSamples) :
      ∀ᵐ ω ∂whiteNoiseLaw,
        ((P ω).map read).map (Prod.map (g.finiteCutEquiv j) (g.finiteValues j)) =
          (inhomogeneousBridgeSkeletonLaw (quenchedSpaceTimeKernel Z ω) a b (g.finiteGrid j).dates).map
            (g.finiteGrid j).splitPositions := by
    let τ := g.interiorDates j
    have hτ : StrictMono τ := strictMono_dates _ (g.valid_finiteGrid j)
    let f (p : C(Icc a.2 b.2, ℝ)) := fun i ↦ p (bridgeInteriorTime (τ i))
    have hf : Measurable f := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
    have hEq : Prod.map (g.finiteCutEquiv j) (g.finiteValues j) ∘ read =
        (g.finiteGrid j).splitPositions ∘ f := funext (sample_readPath_eq_split g j)
    have hm := (g.finiteCutEquiv j).measurable.prodMap (g.measurable_finiteValues j)
    filter_upwards [hP τ hτ] with ω hω
    rw [Measure.map_map hm hRead, hEq, ← Measure.map_map (g.finiteGrid j).splitPositions.measurable hf]
    change ((P ω).map f).map (g.finiteGrid j).splitPositions = _
    rw [show (P ω).map f = _ from hω]
    rfl
  filter_upwards [ae_all_iff.mpr hFDD,ae_quenchedSpaceTimeKernel_composes Z] with ω hF hK
  let K := quenchedSpaceTimeKernel Z ω
  have hmK : Measurable (Function.uncurry K) :=
    (measurable_quenchedSpaceTimeKernel Z hZ).comp (measurable_const.prodMk measurable_id)
  let μ := (P ω).map read
  let _ : IsFiniteMeasure μ := (P ω).isFiniteMeasure_map _
  obtain ⟨Q,hQ,hPro,hLaw⟩ := g.exists_cutCoordinateDisintegration K hmK hK.1 hK.2
    (fun a b _ ↦ quenchedSpaceTimeKernel_ne_top Z ω a b) a b rfl rfl μ hF
  let _ := hQ
  let M := g.cutVolume.withDensity (fun u ↦ g.cutChain K a b u / K a b)
  change μ = M ⊗ₘ Q at hLaw
  let d := g.decodeSegments hd
  let D := Q.map d
  have hd' : Measurable d := g.measurable_decodeSegments hd
  have hD : IsMarkovKernel D := Kernel.IsMarkovKernel.map Q hd'
  refine ⟨D,hD,?_,?_⟩
  · have he : Prod.map id d ∘ read = g.readPath := by
      funext p
      exact Prod.ext rfl (g.decodeSegments_leftInverse hd (g.readPath p).2)
    have h := congrArg (Measure.map (Prod.map id d)) hLaw
    rw [show μ = _ from rfl, Measure.map_map (measurable_id.prodMap hd') hRead, he,
      show Prod.map id d = Prod.map (MeasurableEquiv.refl g.Cuts) d from rfl,
      map_compProd_equiv_left M Q (MeasurableEquiv.refl g.Cuts) d hd'] at h
    change (P ω).map g.readPath = (M.map id) ⊗ₘ ((Q.comap id measurable_id).map d) at h
    rwa [Measure.map_id, Kernel.comap_id] at h
  · have hg : ∀ᵐ x ∂μ, x.2 ∈ range g.encodeSegments :=
      (ae_map_iff hRead.aemeasurable
        ((g.measurableEmbedding_encodeSegments hd).measurableSet_range.preimage measurable_snd)).mpr
        (ae_of_all _ fun p ↦ mem_range_self (g.readPath p).2)
    rw [hLaw] at hg
    filter_upwards [Measure.ae_ae_of_ae_compProd hg] with u hu
    rw [show D u = (Q u).map d from Kernel.map_apply _ hd' _]
    exact g.hasContinuousSegmentLaws_map_decodeSegments hd K a b u (Q u) (hPro u) hu

end HalfSpaceKPZ.BridgeTimeGrid
