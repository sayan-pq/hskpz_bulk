module

public import HalfSpaceKPZ.Probability.ParameterizedBridgePath
public import HalfSpaceKPZ.Probability.MultiCutBridgeDensity

/-! # Projective conditional bridges for an arbitrary finite list of cuts -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal

namespace HalfSpaceKPZ

/-- The cuts and the dated coordinates in each adjoining segment. -/
inductive BridgeTimeGrid : ℝ → ℝ → Type
  | last {s t : ℝ} (hst : s < t) (S : Set (Ioo s t)) : BridgeTimeGrid s t
  | cut {s t : ℝ} (r : Ioo s t) (S : Set (Ioo s r.val))
      (g : BridgeTimeGrid r.val t) : BridgeTimeGrid s t

namespace BridgeTimeGrid

@[expose, reducible] def Cuts : {s t : ℝ} → BridgeTimeGrid s t → Type
  | _, _, .last .. => PUnit
  | _, _, .cut _ _ g => ℝ × g.Cuts

@[expose, reducible] def RawSegments : {s t : ℝ} → BridgeTimeGrid s t → Type
  | _, _, .last _ S => S → ℝ
  | _, _, .cut _ S g => (S → ℝ) × g.RawSegments

@[expose, reducible] def FiniteSamples : {s t : ℝ} → BridgeTimeGrid s t → Type
  | _, _, .last _ S => Finset S
  | _, _, .cut _ S g => Finset S × g.FiniteSamples

instance {s t : ℝ} (g : BridgeTimeGrid s t) : MeasurableSpace g.Cuts :=
  match g with
  | .last .. => inferInstanceAs (MeasurableSpace PUnit)
  | .cut _ _ g =>
    let _ := instMeasurableSpaceCuts g
    inferInstanceAs (MeasurableSpace (ℝ × g.Cuts))

instance {s t : ℝ} (g : BridgeTimeGrid s t) : MeasurableSpace g.RawSegments :=
  match g with
  | .last _ S => inferInstanceAs (MeasurableSpace (S → ℝ))
  | .cut _ S g =>
    let _ := instMeasurableSpaceRawSegments g
    inferInstanceAs (MeasurableSpace ((S → ℝ) × g.RawSegments))

/-- Obtain a finite grid by selecting finitely many observations in each segment. -/
@[expose, reducible] def finiteGrid :
    {s t : ℝ} → (g : BridgeTimeGrid s t) → g.FiniteSamples → BridgeDateGrid
  | _, _, .last _ S => fun (L : Finset S) ↦
    .last (fun i : Fin L.card ↦ (L.orderIsoOfFin rfl i).val.val.val)
  | _, _, .cut r S g => fun (j : Finset S × g.FiniteSamples) ↦
    .cut (fun i : Fin j.1.card ↦ (j.1.orderIsoOfFin rfl i).val.val.val) r.val (g.finiteGrid j.2)

theorem valid_finiteGrid {s t : ℝ} (g : BridgeTimeGrid s t) (j : g.FiniteSamples) :
    (g.finiteGrid j).Valid s t := by
  induction g with
  | last hst S =>
    simp only [BridgeDateGrid.Valid]
    exact ⟨hst,(j.orderIsoOfFin rfl).strictMono,fun i ↦ (j.orderIsoOfFin rfl i).val.val.property⟩
  | cut r S g ih =>
    rcases j with ⟨L,R⟩
    simp only [BridgeDateGrid.Valid]
    exact ⟨r.property.1,(L.orderIsoOfFin rfl).strictMono,
      fun i ↦ (L.orderIsoOfFin rfl i).val.val.property,ih R⟩

/-- Read a segment's coordinates at the selected dates, in order. -/
@[expose] def finiteValues :
    {s t : ℝ} → (g : BridgeTimeGrid s t) → (j : g.FiniteSamples) →
      g.RawSegments → (g.finiteGrid j).SegmentPositions
  | _, _, .last _ S => fun (L : Finset S) (f : S → ℝ) ↦ fun i ↦ f (L.orderIsoOfFin rfl i).val
  | _, _, .cut _ S g => fun (j : Finset S × g.FiniteSamples) (z : (S → ℝ) × g.RawSegments) ↦
    (fun i ↦ z.1 (j.1.orderIsoOfFin rfl i).val, g.finiteValues j.2 z.2)

theorem measurable_finiteValues {s t : ℝ} (g : BridgeTimeGrid s t) (j : g.FiniteSamples) :
    Measurable (g.finiteValues j) := by
  induction g with
  | last h S =>
    exact Measurable.of_eval fun i ↦ measurable_pi_apply (j.orderIsoOfFin rfl i).val
  | cut r S g ih =>
    rcases j with ⟨L,R⟩
    exact (Measurable.of_eval fun i ↦ (measurable_pi_apply (L.orderIsoOfFin rfl i).val).comp
      measurable_fst).prodMk ((ih R).comp measurable_snd)

/-- The cut coordinates are unchanged when a finite set of observations
is selected in the segments. -/
@[expose] def finiteCutEquiv :
    {s t : ℝ} → (g : BridgeTimeGrid s t) → (j : g.FiniteSamples) →
      g.Cuts ≃ᵐ (g.finiteGrid j).CutPositions
  | _, _, .last .. => fun _ ↦ MeasurableEquiv.refl PUnit
  | _, _, .cut _ S g => fun (j : Finset S × g.FiniteSamples) ↦
    (MeasurableEquiv.refl ℝ).prodCongr (g.finiteCutEquiv j.2)

/-- Product Lebesgue measure on the locations of the cuts. -/
@[expose] def cutVolume : {s t : ℝ} → (g : BridgeTimeGrid s t) → Measure g.Cuts
  | _, _, .last .. => Measure.dirac PUnit.unit
  | _, _, .cut _ _ g => (volume : Measure ℝ).prod g.cutVolume

instance {s t : ℝ} (g : BridgeTimeGrid s t) : SigmaFinite g.cutVolume := by
  induction g with
  | last => change SigmaFinite (Measure.dirac PUnit.unit); infer_instance
  | cut r S g ih =>
    change SigmaFinite ((volume : Measure ℝ).prod g.cutVolume)
    infer_instance

theorem measurePreserving_finiteCutEquiv {s t : ℝ} (g : BridgeTimeGrid s t) (j : g.FiniteSamples) :
    MeasurePreserving (g.finiteCutEquiv j) g.cutVolume (g.finiteGrid j).cutVolume := by
  induction g with
  | last h S => exact MeasurePreserving.id _
  | cut r S g ih =>
    rcases j with ⟨L,R⟩
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod (ih R)

/-- Density of the cut coordinates before normalization by the endpoint mass. -/
@[expose] def cutChain (K : SpaceTime → SpaceTime → ℝ≥0∞) :
    {s t : ℝ} → (g : BridgeTimeGrid s t) → SpaceTime → SpaceTime → g.Cuts → ℝ≥0∞
  | _, _, .last .. => fun a b _ ↦ K a b
  | _, _, .cut r _ g => fun a b (q : ℝ × g.Cuts) ↦
    K a (q.1,r.val) * g.cutChain K (q.1,r.val) b q.2

theorem cutChain_finiteCutEquiv {s t : ℝ} (g : BridgeTimeGrid s t) (j : g.FiniteSamples)
    (K : SpaceTime → SpaceTime → ℝ≥0∞) (a b : SpaceTime) (u : g.Cuts) :
    (g.finiteGrid j).cutChain K a b (g.finiteCutEquiv j u) = g.cutChain K a b u := by
  induction g generalizing a with
  | last => rfl
  | cut r S g ih =>
    rcases j with ⟨L,R⟩
    rcases u with ⟨u,v⟩
    exact congrArg (K a (u,r.val) * ·) (ih R (u,r.val) v)

/-- Conditional independence of the raw-coordinate segments with their
projective bridge marginals. -/
@[expose] def HasSegmentLaws (K : SpaceTime → SpaceTime → ℝ≥0∞) :
    {s t : ℝ} → (g : BridgeTimeGrid s t) → SpaceTime → SpaceTime → g.Cuts → Measure g.RawSegments → Prop
  | _, _, .last _ S => fun a b _ (Q : Measure (S → ℝ)) ↦
    IsProjectiveLimit Q (inhomogeneousBridgeFiniteLaw K a b (fun i : S ↦ i.val.val))
  | _, _, .cut r S g => fun a b (p : ℝ × g.Cuts) (Q : Measure ((S → ℝ) × g.RawSegments)) ↦
    ∃ L : Measure (S → ℝ), ∃ R : Measure g.RawSegments,
      IsProbabilityMeasure L ∧ IsProbabilityMeasure R ∧
      Q = L.prod R ∧ IsProjectiveLimit L
        (inhomogeneousBridgeFiniteLaw K a (p.1,r.val) (fun i : S ↦ i.val.val)) ∧
      g.HasSegmentLaws K (p.1,r.val) b p.2 R

/-- Given any measurable family of cut coordinates and endpoints, the
independent projective segment laws form a measurable Markov kernel. -/
theorem exists_rawSegmentKernel {s t : ℝ} (g : BridgeTimeGrid s t)
    {E : Type*} [MeasurableSpace E] (K : SpaceTime → SpaceTime → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (hC : ComposesInSpace K)
    (h0 : ∀ a b, a.2 < b.2 → K a b ≠ 0) (hTop : ∀ a b, a.2 < b.2 → K a b ≠ ⊤)
    (a b : E → SpaceTime) (ha : Measurable a) (hb : Measurable b)
    (ha' : ∀ e, (a e).2 = s) (hb' : ∀ e, (b e).2 = t) (u : E → g.Cuts) (hu : Measurable u) :
    ∃ P : Kernel E g.RawSegments, IsMarkovKernel P ∧
      ∀ e, g.HasSegmentLaws K (a e) (b e) (u e) (P e) := by
  induction g generalizing a b with
  | last hst S =>
    obtain ⟨P,hPm,hP⟩ := exists_inhomogeneousBridgeProductKernel
      (fun _ : E ↦ K) (hK.comp measurable_snd) (fun _ ↦ hC)
      a b ha hb (fun e ↦ h0 _ _ (ha' e ▸ hb' e ▸ hst))
      (fun e ↦ hTop _ _ (ha' e ▸ hb' e ▸ hst)) (fun i : S ↦ i.val.val)
      (fun _ _ h ↦ h) (fun e i ↦ by rw [ha' e,hb' e]; exact i.val.property)
    exact ⟨P,hPm,hP⟩
  | cut r S g ih =>
    let c (e : E) : SpaceTime := ((u e).1,r.val)
    have hc : Measurable c := hu.fst.prodMk measurable_const
    obtain ⟨L,hLm,hL⟩ := exists_inhomogeneousBridgeProductKernel
      (fun _ : E ↦ K) (hK.comp measurable_snd) (fun _ ↦ hC)
      a c ha hc (fun e ↦ h0 _ _ (ha' e ▸ r.property.1))
      (fun e ↦ hTop _ _ (ha' e ▸ r.property.1)) (fun i : S ↦ i.val.val)
      (fun _ _ h ↦ h) (fun e i ↦ by rw [ha' e]; exact i.val.property)
    obtain ⟨R,hRm,hR⟩ := ih c b hc hb (fun _ ↦ rfl) hb' (fun e ↦ (u e).2) hu.snd
    let _ := hLm
    let _ := hRm
    refine ⟨L ×ₖ R,Kernel.IsMarkovKernel.prod _ _,fun e ↦ ?_⟩
    exact ⟨L e,R e,inferInstance,inferInstance,Kernel.prod_apply _ _ _,hL e,hR e⟩

theorem map_finiteValues_of_hasSegmentLaws {s t : ℝ} (g : BridgeTimeGrid s t)
    (K : SpaceTime → SpaceTime → ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (a b : SpaceTime) (u : g.Cuts) (P : Measure g.RawSegments) (hP : g.HasSegmentLaws K a b u P)
    (j : g.FiniteSamples) :
    P.map (g.finiteValues j) = (g.finiteGrid j).segmentKernel K a b (g.finiteCutEquiv j u) := by
  induction g generalizing a with
  | last hst S =>
    change P.map (fun z i ↦ z (j.orderIsoOfFin rfl i).val) =
      (BridgeDateGrid.last (fun i ↦ (j.orderIsoOfFin rfl i).val.val.val)).segmentKernel K a b
        PUnit.unit
    rw [BridgeDateGrid.segmentKernel_last_apply _ hK]
    exact map_inhomogeneousBridgePathLaw_coordinates a b (fun i : S ↦ i.val.val) hP
      (fun i ↦ (j.orderIsoOfFin rfl i).val) (j.orderIsoOfFin rfl).strictMono
  | cut r S g ih =>
    rcases u with ⟨u,v⟩
    rcases j with ⟨L,R⟩
    rcases hP with ⟨Q,W,hQ,hW,rfl,hQL,hWR⟩
    let _ := hQ
    let _ := hW
    let f (z : S → ℝ) (i : Fin L.card) := z (L.orderIsoOfFin rfl i).val
    have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply _
    change (Q.prod W).map (Prod.map f (g.finiteValues R)) =
      (BridgeDateGrid.cut (fun i : Fin L.card ↦ (L.orderIsoOfFin rfl i).val.val.val)
        r.val (g.finiteGrid R)).segmentKernel K a b (u,g.finiteCutEquiv R v)
    rw [← Measure.map_prod_map _ _ hf (g.measurable_finiteValues R),
      BridgeDateGrid.segmentKernel_cut_apply _ hK, ih (u,r.val) v W hWR R]
    exact congrArg (fun μ : Measure (Fin L.card → ℝ) ↦
      μ.prod ((g.finiteGrid R).segmentKernel K (u,r.val) b (g.finiteCutEquiv R v)))
      (map_inhomogeneousBridgePathLaw_coordinates a (u,r.val) (fun i : S ↦ i.val.val)
        hQL (fun i ↦ (L.orderIsoOfFin rfl i).val) (L.orderIsoOfFin rfl).strictMono)

private def segmentCylinders : {s t : ℝ} → (g : BridgeTimeGrid s t) → Set (Set g.RawSegments)
  | _, _, .last _ S => measurableCylinders (fun _ : S ↦ ℝ)
  | _, _, .cut _ S g => image2 (· ×ˢ ·) (measurableCylinders (fun _ : S ↦ ℝ)) g.segmentCylinders

private theorem univ_mem_segmentCylinders {s t : ℝ} (g : BridgeTimeGrid s t) :
    univ ∈ g.segmentCylinders := by
  induction g with
  | last => exact univ_mem_measurableCylinders _
  | cut r S g ih =>
    rw [← univ_prod_univ]
    exact mem_image2_of_mem (univ_mem_measurableCylinders _) ih

private theorem isPiSystem_segmentCylinders {s t : ℝ} (g : BridgeTimeGrid s t) :
    IsPiSystem g.segmentCylinders := by
  induction g with
  | last => exact isPiSystem_measurableCylinders
  | cut r S g ih => exact isPiSystem_measurableCylinders.prod ih

private theorem generateFrom_segmentCylinders {s t : ℝ} (g : BridgeTimeGrid s t) :
    MeasurableSpace.generateFrom g.segmentCylinders = (inferInstance : MeasurableSpace g.RawSegments) := by
  induction g with
  | last => exact generateFrom_measurableCylinders
  | cut r S g ih =>
    exact generateFrom_eq_prod generateFrom_measurableCylinders ih
      ⟨fun _ ↦ univ, fun _ ↦ univ_mem_measurableCylinders _, iUnion_const _⟩
      ⟨fun _ ↦ univ, fun _ ↦ univ_mem_segmentCylinders g, iUnion_const _⟩

private theorem segmentCylinders_is_finiteValues_preimage {s t : ℝ} (g : BridgeTimeGrid s t)
    (A : Set g.RawSegments) (hA : A ∈ g.segmentCylinders) :
    ∃ (j : g.FiniteSamples) (V : Set (g.finiteGrid j).SegmentPositions),
      MeasurableSet V ∧ A = g.finiteValues j ⁻¹' V := by
  induction g with
  | last hst S =>
    obtain ⟨L,V,hV,rfl⟩ := (mem_measurableCylinders A).mp hA
    let c := inhomogeneousBridgeCoordinates L
    refine ⟨L,c ⁻¹' V,hV.preimage c.measurable,?_⟩
    have he (x : S → ℝ) : c ((BridgeTimeGrid.last hst S).finiteValues L x) = L.restrict x := by
      funext j
      obtain ⟨i,rfl⟩ := (L.orderIsoOfFin rfl).surjective j
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : L ↦ ℝ)
        ((L.orderIsoOfFin rfl).toEquiv) _ i
    exact Set.ext fun x ↦ by change L.restrict x ∈ V ↔ _; rw [mem_preimage, mem_preimage, he]
  | cut r S g ih =>
    obtain ⟨A,hA,B,hB,rfl⟩ := hA
    obtain ⟨L,V,hV,rfl⟩ := (mem_measurableCylinders A).mp hA
    obtain ⟨R,W,hW,rfl⟩ := ih B hB
    let c := inhomogeneousBridgeCoordinates L
    refine ⟨(L,R),(c ⁻¹' V) ×ˢ W,(hV.preimage c.measurable).prod hW,?_⟩
    have he (x : S → ℝ) : c (fun i ↦ x (L.orderIsoOfFin rfl i).val) = L.restrict x := by
      funext j
      obtain ⟨i,rfl⟩ := (L.orderIsoOfFin rfl).surjective j
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : L ↦ ℝ)
        ((L.orderIsoOfFin rfl).toEquiv) _ i
    ext x
    change L.restrict x.1 ∈ V ∧ g.finiteValues R x.2 ∈ W ↔
      c (fun i ↦ x.1 (L.orderIsoOfFin rfl i).val) ∈ V ∧ g.finiteValues R x.2 ∈ W
    rw [he]

/-- The joint laws of the cuts and all finite groups of intervening
observations determine the joint coordinate law. -/
theorem measure_eq_of_cut_and_finiteValues {s t : ℝ} (g : BridgeTimeGrid s t)
    (μ ν : Measure (g.Cuts × g.RawSegments)) [IsFiniteMeasure μ]
    (h : ∀ j : g.FiniteSamples,
      μ.map (Prod.map (g.finiteCutEquiv j) (g.finiteValues j)) =
        ν.map (Prod.map (g.finiteCutEquiv j) (g.finiteValues j))) : μ = ν := by
  let C := image2 (· ×ˢ ·) {A : Set g.Cuts | MeasurableSet A} g.segmentCylinders
  have hGen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (g.Cuts × g.RawSegments)) :=
    generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet (generateFrom_segmentCylinders g)
      isCountablySpanning_measurableSet
      ⟨fun _ ↦ univ, fun _ ↦ univ_mem_segmentCylinders g,iUnion_const _⟩
  have hPi : IsPiSystem C := MeasurableSpace.isPiSystem_measurableSet.prod (isPiSystem_segmentCylinders g)
  have hUn : univ ∈ C := by
    rw [← univ_prod_univ]
    exact mem_image2_of_mem (show univ ∈ {A : Set g.Cuts | MeasurableSet A} from
      MeasurableSet.univ) (univ_mem_segmentCylinders g)
  apply Measure.ext_of_generateFrom_of_iUnion C (fun _ ↦ univ) hGen.symm hPi
    (iUnion_const _) (fun _ ↦ hUn) (fun _ ↦ measure_ne_top _ _)
  rintro _ ⟨A,hA,B,hB,rfl⟩
  obtain ⟨j,V,hV,rfl⟩ := segmentCylinders_is_finiteValues_preimage g B hB
  let e := g.finiteCutEquiv j
  have hm : Measurable (Prod.map e (g.finiteValues j)) := e.measurable.prodMap (g.measurable_finiteValues j)
  have hA' : MeasurableSet (e.symm ⁻¹' A) := (show MeasurableSet A from hA).preimage e.symm.measurable
  have he : A ×ˢ (g.finiteValues j ⁻¹' V) =
      (Prod.map e (g.finiteValues j)) ⁻¹' ((e.symm ⁻¹' A) ×ˢ V) := by ext z; simp
  change μ (A ×ˢ (g.finiteValues j ⁻¹' V)) = ν (A ×ˢ (g.finiteValues j ⁻¹' V))
  rw [he, ← Measure.map_apply hm (hA'.prod hV), ← Measure.map_apply hm (hA'.prod hV), h j]

theorem map_compProd_equiv_left
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) [SFinite μ] (P : Kernel A B) [IsMarkovKernel P]
    (e : A ≃ᵐ C) (f : B → D) (hf : Measurable f) :
    (μ ⊗ₘ P).map (Prod.map e f) = (μ.map e) ⊗ₘ ((P.comap e.symm e.symm.measurable).map f) := by
  let Q := (P.comap e.symm e.symm.measurable).map f
  let _ : IsMarkovKernel Q := Kernel.IsMarkovKernel.map _ hf
  have he : Measurable (Prod.map e f) := e.measurable.prodMap hf
  ext A hA
  change ((μ ⊗ₘ P).map (Prod.map e f)) A = ((μ.map e) ⊗ₘ Q) A
  rw [Measure.map_apply he hA, Measure.compProd_apply (hA.preimage he), Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) e.measurable]
  apply lintegral_congr
  intro z
  rw [Kernel.map_apply _ hf _, Kernel.comap_apply, MeasurableEquiv.symm_apply_apply,
    Measure.map_apply hf (measurable_prodMk_left hA)]
  rfl

private theorem map_withDensity_measurePreserving_equiv
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} (e : A ≃ᵐ B) (he : MeasurePreserving e μ ν) (d : A → ℝ≥0∞) :
    (μ.withDensity d).map e = ν.withDensity (d ∘ e.symm) := by
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (hA.preimage e.measurable),
    withDensity_apply _ hA, ← lintegral_indicator (hA.preimage e.measurable), ← lintegral_indicator hA,
    ← (he.symm e).lintegral_comp_emb e.symm.measurableEmbedding ((e ⁻¹' A).indicator d)]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp, indicator_of_mem (show e.symm p ∈ e ⁻¹' A by simpa)]
    rfl
  · rw [indicator_of_notMem hp, indicator_of_notMem (show e.symm p ∉ e ⁻¹' A by simpa)]

/-- Given the finite bridge laws with the designated cuts marked, the
conditional laws of the full coordinate segments have the independent
projective bridge laws for any number of cuts. -/
theorem exists_cutCoordinateDisintegration {s t : ℝ}
    (g : BridgeTimeGrid s t) (K : SpaceTime → SpaceTime → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (hC : ComposesInSpace K)
    (h0 : ∀ a b, a.2 < b.2 → K a b ≠ 0)
    (hTop : ∀ a b, a.2 < b.2 → K a b ≠ ⊤)
    (a b : SpaceTime) (ha : a.2 = s) (hb : b.2 = t)
    (μ : Measure (g.Cuts × g.RawSegments)) [IsFiniteMeasure μ]
    (hμ : ∀ j : g.FiniteSamples, μ.map (Prod.map (g.finiteCutEquiv j) (g.finiteValues j)) =
      (inhomogeneousBridgeSkeletonLaw K a b (g.finiteGrid j).dates).map
        (g.finiteGrid j).splitPositions) :
    ∃ P : Kernel g.Cuts g.RawSegments, IsMarkovKernel P ∧
      (∀ u, g.HasSegmentLaws K a b u (P u)) ∧
      μ = (g.cutVolume.withDensity (fun u ↦ g.cutChain K a b u / K a b)) ⊗ₘ P := by
  obtain ⟨P,hPm,hP⟩ := exists_rawSegmentKernel g K hK hC h0 hTop (fun _ : g.Cuts ↦ a)
    (fun _ ↦ b) measurable_const measurable_const (fun _ ↦ ha) (fun _ ↦ hb) id measurable_id
  let _ := hPm
  refine ⟨P,hPm,hP,?_⟩
  let M := g.cutVolume.withDensity (fun u ↦ g.cutChain K a b u / K a b)
  change μ = M ⊗ₘ P
  apply measure_eq_of_cut_and_finiteValues g
  intro j
  let G := g.finiteGrid j
  let e := g.finiteCutEquiv j
  let f := g.finiteValues j
  have hG : G.Valid a.2 b.2 := ha.symm ▸ hb.symm ▸ g.valid_finiteGrid j
  rw [hμ j, BridgeDateGrid.map_skeletonLaw_splitPositions G K hK hC h0 hTop a b hG,
    map_compProd_equiv_left M P e f (g.measurable_finiteValues j)]
  have hM : M.map e = G.cutVolume.withDensity (fun u ↦ G.cutChain K a b u / K a b) := by
    rw [map_withDensity_measurePreserving_equiv e (g.measurePreserving_finiteCutEquiv j)]
    congr 1
    funext u
    change g.cutChain K a b (e.symm u) / K a b = _
    rw [← g.cutChain_finiteCutEquiv j K a b (e.symm u),
      show g.finiteCutEquiv j (e.symm u) = u from e.apply_symm_apply u]
  rw [hM]
  have hP' : (P.comap e.symm e.symm.measurable).map f = G.segmentKernel K a b := by
    ext1 u
    rw [Kernel.map_apply _ (g.measurable_finiteValues j), Kernel.comap_apply]
    have hF := g.map_finiteValues_of_hasSegmentLaws K hK a b (e.symm u) (P (e.symm u)) (hP _) j
    change (P (e.symm u)).map f = _
    rw [hF, show g.finiteCutEquiv j (e.symm u) = u from e.apply_symm_apply u]
  rw [hP']

end BridgeTimeGrid

end HalfSpaceKPZ
