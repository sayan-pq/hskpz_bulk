module

public import HalfSpaceKPZ.Polymer.LandscapeMaxComposition
public import HalfSpaceKPZ.Polymer.LandscapeSheetIndependence
public import HalfSpaceKPZ.Probability.PathLaws
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Identification from independent sheets on a finite time grid -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem sSup_range_comp_dense {D : Type*} [Nonempty D] {φ : D → ℝ} (hφ : DenseRange φ)
    {f : ℝ → ℝ} (hf : Continuous f) (hB : BddAbove (range f)) :
    sSup (range (f ∘ φ)) = sSup (range f) := by
  have hsub : range (f ∘ φ) ⊆ range f := by
    rintro _ ⟨x,rfl⟩
    exact ⟨φ x,rfl⟩
  have hC : BddAbove (range (f ∘ φ)) := hB.mono hsub
  apply le_antisymm (csSup_le (range_nonempty _) fun x hx => le_csSup hB (hsub hx))
  apply csSup_le (range_nonempty _)
  rintro _ ⟨z,rfl⟩
  exact closure_minimal (by rintro _ ⟨x,rfl⟩; exact le_csSup hC (mem_range_self x))
    (isClosed_le hf continuous_const) (hφ z)

/-- One finite-grid evaluation, with zero assigned when the time indices are not increasing. -/
@[expose] def landscapeGridEval {n : ℕ} {D : Type*} (φ : D → ℝ) (τ : Fin (n+1) → ℝ)
    (L : C(SHEEndpointDomain univ,ℝ)) (i j : Fin (n+1)) (x y : D) : ℝ :=
  if h : τ i < τ j then L ⟨((φ x,τ i),(φ y,τ j)),mem_univ _,mem_univ _,h⟩ else 0

/-- The restrictions of the (n) adjacent sheets to the chosen spatial grid. -/
@[expose] def landscapeGridAdjacent {n : ℕ} {D : Type*} (φ : D → ℝ) (τ : Fin (n+1) → ℝ)
    (L : C(SHEEndpointDomain univ,ℝ)) (i : Fin n) (x y : D) : ℝ :=
  landscapeGridEval φ τ L i.castSucc i.succ x y

/-- The directed cut used to compose two successive portions of a finite time grid. -/
@[expose] def landscapeGridCut {n : ℕ} {D : Type*} (φ : D → ℝ) (τ : Fin (n+1) → ℝ)
    (hτ : StrictMono τ) (i j k : Fin (n+1)) (hij : i < j) (hjk : j < k) (x y : D) :
    SHECutDomain univ := ⟨(((φ x,τ i),(φ y,τ k)),τ j),mem_univ _,mem_univ _,hτ hij,hτ hjk⟩

private def gridExtend {n : ℕ} {D : Type*} (A : Fin n → D → D → ℝ) (i : ℕ) : D → D → ℝ :=
  if h : i < n then A ⟨i,h⟩ else fun _ _ => 0

private def gridIterate {D : Type*} (A : ℕ → D → D → ℝ) : ℕ → ℕ → D → D → ℝ
  | 0, i, x, y => A i x y
  | k+1, i, x, y => ⨆ z : D, gridIterate A k i x z + A (i+k+1) z y

private theorem measurable_gridExtend {n : ℕ} {D : Type*} (i : ℕ) (x y : D) :
    Measurable (fun A : Fin n → D → D → ℝ => gridExtend A i x y) := by
  unfold gridExtend
  split_ifs
  · exact (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (measurable_pi_apply _))
  · exact measurable_const

private theorem measurable_gridIterate {n : ℕ} {D : Type*} [Countable D] (k i : ℕ) (x y : D) :
    Measurable (fun A : Fin n → D → D → ℝ => gridIterate (gridExtend A) k i x y) := by
  induction k generalizing i x y with
  | zero => exact measurable_gridExtend i x y
  | succ k ih =>
    exact Measurable.iSup fun z => (ih i x z).add (measurable_gridExtend (i+k+1) z y)

/-- A measurable operation that reconstructs all grid evaluations from the adjacent
sheets by taking successive countable spatial suprema. -/
def landscapeGridFromAdjacent {n : ℕ} {D : Type*} (A : Fin n → D → D → ℝ)
    (i j : Fin (n+1)) (x y : D) : ℝ :=
  if i < j then gridIterate (gridExtend A) (j.val-i.val-1) i.val x y else 0

theorem measurable_landscapeGridFromAdjacent {n : ℕ} {D : Type*} [Countable D] :
    Measurable (landscapeGridFromAdjacent (n := n) (D := D)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j =>
    Measurable.of_eval fun x => Measurable.of_eval fun y => ?_
  unfold landscapeGridFromAdjacent
  split_ifs
  · exact measurable_gridIterate _ i.val x y
  · exact measurable_const

/-- Countable spatial composition on the cuts of a finite time grid determines
every evaluation on that grid from its adjacent sheets. -/
theorem landscapeGridEval_eq_fromAdjacent {n : ℕ} {D : Type*} [Nonempty D]
    (φ : D → ℝ) (hφ : DenseRange φ) (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ)
    (L : C(SHEEndpointDomain univ,ℝ))
    (hComp : ∀ (i j k : Fin (n+1)) (hij : i < j) (hjk : j < k) (x y : D),
      let u := landscapeGridCut φ τ hτ i j k hij hjk x y
      BddAbove (range (landscapeCutSlice L u)) ∧
        L (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice L u))) :
    landscapeGridEval φ τ L = landscapeGridFromAdjacent (landscapeGridAdjacent φ τ L) := by
  let A := landscapeGridAdjacent φ τ L
  have hStep (k i : ℕ) (hi : i+k+1 < n+1) (x y : D) :
      gridIterate (gridExtend A) k i x y =
        landscapeGridEval φ τ L ⟨i,by omega⟩ ⟨i+k+1,hi⟩ x y := by
    induction k generalizing i x y with
    | zero =>
      have h : i < n := by omega
      simp only [gridIterate,gridExtend,dite_eq_left h,A,landscapeGridAdjacent]
      rfl
    | succ k ih =>
      let a : Fin (n+1) := ⟨i,by omega⟩
      let b : Fin (n+1) := ⟨i+k+1,by omega⟩
      let c : Fin (n+1) := ⟨i+(k+1)+1,hi⟩
      have hab : a < b := by change i < i+k+1; omega
      have hbc : b < c := by change i+k+1 < i+(k+1)+1; omega
      let u := landscapeGridCut φ τ hτ a b c hab hbc x y
      have hC : Continuous (landscapeCutSlice L u) :=
        (continuous_landscapeCutSlice L).comp (continuous_const.prodMk continuous_id)
      have h := hComp a b c hab hbc x y
      change BddAbove (range (landscapeCutSlice L u)) ∧
        L (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice L u)) at h
      have hterm (z : D) :
          gridIterate (gridExtend A) k i x z + gridExtend A (i+k+1) z y = landscapeCutSlice L u (φ z) := by
        have hb : i+k+1 < n := by omega
        rw [ih i (by omega), gridExtend, dite_eq_left hb]
        change landscapeGridEval φ τ L a b x z + landscapeGridEval φ τ L b c z y = _
        rw [landscapeGridEval,dite_eq_left (hτ hab),landscapeGridEval,dite_eq_left (hτ hbc)]
        rfl
      change (⨆ z : D, _) = landscapeGridEval φ τ L a c x y
      simp_rw [hterm]
      rw [iSup, show (fun z => landscapeCutSlice L u (φ z)) = landscapeCutSlice L u ∘ φ from rfl,
        sSup_range_comp_dense hφ hC h.1, ← h.2]
      rw [landscapeGridEval,dite_eq_left (hτ (hab.trans hbc))]
      rfl
  funext i j x y
  unfold landscapeGridFromAdjacent
  split_ifs with hij
  · have hk := hStep (j.val-i.val-1) i.val (by have := i.isLt; have := j.isLt; omega) x y
    have hj : i.val+(j.val-i.val-1)+1 = j.val := by
      change i.val < j.val at hij
      omega
    exact (hk.trans (congrArg (fun v => landscapeGridEval φ τ L i v x y) (Fin.ext hj))).symm
  · rw [landscapeGridEval,dite_eq_right (fun h => hij (hτ.lt_iff_lt.mp h))]

private theorem ae_landscapeGridComposition {Ω D : Type*} [MeasurableSpace Ω] [Countable D]
    {μ : Measure Ω} {L : Ω → C(SHEEndpointDomain univ,ℝ)}
    (h : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂μ, BddAbove (range (landscapeCutSlice (L ω) u)) ∧
      L ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (L ω) u)))
    {n : ℕ} (φ : D → ℝ) (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ) :
    ∀ᵐ ω ∂μ, ∀ (i j k : Fin (n+1)) (hij : i < j) (hjk : j < k) (x y : D),
      let u := landscapeGridCut φ τ hτ i j k hij hjk x y
      BddAbove (range (landscapeCutSlice (L ω) u)) ∧
        L ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (L ω) u)) := by
  simp only [ae_all_iff]
  intro i j k hij hjk x y
  exact h (landscapeGridCut φ τ hτ i j k hij hjk x y)

/-- On any finite time grid, matching independent adjacent sheet laws and matching
max-composition on the fixed cuts determine the same joint grid evaluation law. -/
theorem map_landscapeGridEval_eq_of_adjacentSheetLaws
    {Ω Ω' D : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable D] [Nonempty D]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : Ω → C(SHEEndpointDomain univ,ℝ)) (R : Ω' → C(SHEEndpointDomain univ,ℝ))
    (mL : AEMeasurable L μ) (mR : AEMeasurable R ν)
    (hLC : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂μ, BddAbove (range (landscapeCutSlice (L ω) u)) ∧
      L ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (L ω) u)))
    (hRC : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂ν, BddAbove (range (landscapeCutSlice (R ω) u)) ∧
      R ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (R ω) u)))
    {n : ℕ} (φ : D → ℝ) (hφ : DenseRange φ) (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ)
    (hLI : iIndepFun (fun i : Fin n => landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ L) μ)
    (hRI : iIndepFun (fun i : Fin n => landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ R) ν)
    (hAdj : ∀ i : Fin n, μ.map (landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ L) =
      ν.map (landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ R)) :
    μ.map (landscapeGridEval φ τ ∘ L) = ν.map (landscapeGridEval φ τ ∘ R) := by
  let A (i : Fin n) : C(SHEEndpointDomain univ,ℝ) → C(ℝ × ℝ,ℝ) :=
    landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i)))
  have mA (i : Fin n) : Measurable (A i) := (continuous_landscapeTimeSheet _).measurable
  have mAL (i : Fin n) : AEMeasurable (A i ∘ L) μ := (mA i).comp_aemeasurable mL
  have mAR (i : Fin n) : AEMeasurable (A i ∘ R) ν := (mA i).comp_aemeasurable mR
  have mAL' : AEMeasurable (fun ω i => A i (L ω)) μ := AEMeasurable.of_eval mAL
  have mAR' : AEMeasurable (fun ω i => A i (R ω)) ν := AEMeasurable.of_eval mAR
  let E (a : Fin n → C(ℝ × ℝ,ℝ)) (i : Fin n) (x y : D) := a i (φ x,φ y)
  have mE : Measurable E := Measurable.of_eval fun i => Measurable.of_eval fun x =>
    Measurable.of_eval fun y => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hEa (L' : C(SHEEndpointDomain univ,ℝ)) : landscapeGridAdjacent φ τ L' = E (fun i => A i L') := by
    funext i x y
    unfold landscapeGridAdjacent landscapeGridEval
    rw [dite_eq_left (hτ (Fin.castSucc_lt_succ (i := i)))]
    rfl
  have hAL : landscapeGridAdjacent φ τ ∘ L = E ∘ (fun ω i => A i (L ω)) := funext fun ω => hEa (L ω)
  have hAR : landscapeGridAdjacent φ τ ∘ R = E ∘ (fun ω i => A i (R ω)) := funext fun ω => hEa (R ω)
  have mAdjL : AEMeasurable (landscapeGridAdjacent φ τ ∘ L) μ := by
    rw [hAL]
    exact mE.comp_aemeasurable mAL'
  have mAdjR : AEMeasurable (landscapeGridAdjacent φ τ ∘ R) ν := by
    rw [hAR]
    exact mE.comp_aemeasurable mAR'
  have hJ : μ.map (fun ω i => A i (L ω)) = ν.map (fun ω i => A i (R ω)) :=
    (hLI.map_fun_eq_pi_map mAL).trans ((congrArg Measure.pi (funext hAdj)).trans (hRI.map_fun_eq_pi_map mAR).symm)
  have hAdj' : μ.map (landscapeGridAdjacent φ τ ∘ L) = ν.map (landscapeGridAdjacent φ τ ∘ R) := by
    rw [hAL,hAR,← AEMeasurable.map_map_of_aemeasurable mE.aemeasurable mAL',
      ← AEMeasurable.map_map_of_aemeasurable mE.aemeasurable mAR',hJ]
  have hL' : landscapeGridEval φ τ ∘ L =ᵐ[μ] landscapeGridFromAdjacent ∘ landscapeGridAdjacent φ τ ∘ L :=
    (ae_landscapeGridComposition hLC φ τ hτ).mono fun ω hω => landscapeGridEval_eq_fromAdjacent φ hφ τ hτ (L ω) hω
  have hR' : landscapeGridEval φ τ ∘ R =ᵐ[ν] landscapeGridFromAdjacent ∘ landscapeGridAdjacent φ τ ∘ R :=
    (ae_landscapeGridComposition hRC φ τ hτ).mono fun ω hω => landscapeGridEval_eq_fromAdjacent φ hφ τ hτ (R ω) hω
  rw [Measure.map_congr hL',Measure.map_congr hR',
    ← AEMeasurable.map_map_of_aemeasurable measurable_landscapeGridFromAdjacent.aemeasurable mAdjL,
    ← AEMeasurable.map_map_of_aemeasurable measurable_landscapeGridFromAdjacent.aemeasurable mAdjR,hAdj']

/-- Fixed-cut composition, independence of the adjacent sheets and their marginal laws
determine the law of the full continuous field. A countable spatial set containing the
requested endpoints suffices on each finite time grid. -/
theorem map_eq_of_landscapeGridComposition
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : Ω → C(SHEEndpointDomain univ,ℝ)) (R : Ω' → C(SHEEndpointDomain univ,ℝ))
    (mL : AEMeasurable L μ) (mR : AEMeasurable R ν)
    (hLC : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂μ, BddAbove (range (landscapeCutSlice (L ω) u)) ∧
      L ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (L ω) u)))
    (hRC : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂ν, BddAbove (range (landscapeCutSlice (R ω) u)) ∧
      R ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (R ω) u)))
    (hLI : ∀ {n : ℕ} (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ),
      iIndepFun (fun i : Fin n => landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ L) μ)
    (hRI : ∀ {n : ℕ} (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ),
      iIndepFun (fun i : Fin n => landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ R) ν)
    (hMarg : ∀ (s t : ℝ) (hst : s < t),
      μ.map (landscapeTimeSheet hst ∘ L) = ν.map (landscapeTimeSheet hst ∘ R)) :
    μ.map L = ν.map R := by
  classical
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  apply measure_eq_of_map_finset_eval_eq
  intro F
  let S := insert (0:ℝ) ((F.image (fun e => e.val.1.2)) ∪ (F.image (fun e => e.val.2.2)))
  let n := S.card-1
  have hS : S.card = n+1 := by
    have hn : 0 < S.card := Finset.card_pos.mpr ⟨0,Finset.mem_insert_self _ _⟩
    unfold n
    omega
  let E := S.orderIsoOfFin hS
  let τ (i : Fin (n+1)) : ℝ := (E i).val
  have hτ : StrictMono τ := E.strictMono
  have hSm₀ (e : F) : e.val.val.1.2 ∈ S := by
    unfold S
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.property))
  have hSm₁ (e : F) : e.val.val.2.2 ∈ S := by
    unfold S
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.property))
  let I (e : F) : Fin (n+1) := E.symm ⟨e.val.val.1.2,hSm₀ e⟩
  let J (e : F) : Fin (n+1) := E.symm ⟨e.val.val.2.2,hSm₁ e⟩
  have hI (e : F) : τ (I e) = e.val.val.1.2 := congrArg Subtype.val (E.apply_symm_apply _)
  have hJ (e : F) : τ (J e) = e.val.val.2.2 := congrArg Subtype.val (E.apply_symm_apply _)
  let D := ℚ ⊕ (F ⊕ F)
  let φ : D → ℝ := Sum.elim (fun q : ℚ => q) (Sum.elim (fun e => e.val.val.1.1) (fun e => e.val.val.2.1))
  have hφ : DenseRange φ := Rat.denseRange_cast.mono (by rintro _ ⟨q,rfl⟩; exact ⟨Sum.inl q,rfl⟩)
  let select (g : Fin (n+1) → Fin (n+1) → D → D → ℝ) (e : F) :=
    g (I e) (J e) (.inr (.inl e)) (.inr (.inr e))
  have mSelect : Measurable select := by
    refine Measurable.of_eval fun e => ?_
    unfold select
    fun_prop
  have hSelect (A : C(SHEEndpointDomain univ,ℝ)) :
      F.restrict (⇑A) = select (landscapeGridEval φ τ A) := by
    funext e
    change A e.val = landscapeGridEval φ τ A (I e) (J e) (.inr (.inl e)) (.inr (.inr e))
    have he : τ (I e) < τ (J e) := by rw [hI,hJ]; exact e.val.property.2.2
    rw [landscapeGridEval,dite_eq_left he]
    congr 1
    apply Subtype.ext
    simp [φ,hI,hJ]
  have hGrid := map_landscapeGridEval_eq_of_adjacentSheetLaws L R mL mR hLC hRC φ hφ τ hτ
    (hLI τ hτ) (hRI τ hτ) (fun i => hMarg _ _ (hτ (Fin.castSucc_lt_succ (i := i))))
  have mEval : Measurable (fun A : C(SHEEndpointDomain univ,ℝ) => F.restrict (⇑A)) :=
    Measurable.of_eval fun e => (continuous_eval_const e.val).measurable
  rw [AEMeasurable.map_map_of_aemeasurable mEval.aemeasurable mL,
    AEMeasurable.map_map_of_aemeasurable mEval.aemeasurable mR]
  rw [show (fun A : C(SHEEndpointDomain univ,ℝ) => F.restrict (⇑A)) = select ∘ landscapeGridEval φ τ from
    funext hSelect]
  simp only [Function.comp_assoc]
  have mGrid : Measurable (landscapeGridEval φ τ) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j =>
      Measurable.of_eval fun x => Measurable.of_eval fun y => ?_
    unfold landscapeGridEval
    split_ifs
    · exact (continuous_eval_const _).measurable
    · exact measurable_const
  rw [← AEMeasurable.map_map_of_aemeasurable mSelect.aemeasurable (mGrid.comp_aemeasurable mL),
    ← AEMeasurable.map_map_of_aemeasurable mSelect.aemeasurable (mGrid.comp_aemeasurable mR),hGrid]

/-- A full-space compact-open subsequential limit has the canonical field law
once the canonical composition and adjacent-sheet independence are available,
and the fixed-interval Airy sheet marginal laws agree. -/
theorem map_landscapeLimit_eq_of_canonicalSheetLaws
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : Measure Ω} {μ : Measure Ω'} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X N ω e = landscapeSHEHeight Z (hT N) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ)) (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν)
    (R : Ω' → C(SHEEndpointDomain univ,ℝ)) (mR : AEMeasurable R μ)
    (hRC : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂μ, BddAbove (range (landscapeCutSlice (R ω) u)) ∧
      R ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (R ω) u)))
    (hRI : ∀ {n : ℕ} (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ),
      iIndepFun (fun i : Fin n => landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ R) μ)
    (hMarg : ∀ (s t : ℝ) (hst : s < t),
      ν.map (landscapeTimeSheet hst ∘ L) = μ.map (landscapeTimeSheet hst ∘ R)) :
    ν.map L = μ.map R := by
  refine map_eq_of_landscapeGridComposition L R hL.aemeasurable_limit mR
    (ae_landscapeMaxComposition_of_tendstoInDistribution Z mZ hLaw T hT hScale X hX L hL)
    hRC ?_ hRI hMarg
  intro n τ hτ
  have hd : Pairwise fun i j : Fin n => Disjoint (Ioo (τ i.castSucc) (τ i.succ)) (Ioo (τ j.castSucc) (τ j.succ)) := by
    intro i j hij
    refine disjoint_left.mpr fun z hi hj => ?_
    rcases lt_or_gt_of_ne hij with hij | hij
    · have hle : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; omega
      exact (not_lt_of_ge (hτ.monotone hle)) (hj.1.trans hi.2)
    · have hle : j.succ ≤ i.castSucc := by change j.val+1 ≤ i.val; omega
      exact (not_lt_of_ge (hτ.monotone hle)) (hi.1.trans hj.2)
  exact iIndepFun_landscapeTimeSheet_of_tendstoInDistribution
    (fun i : Fin n => τ i.castSucc) (fun i : Fin n => τ i.succ)
    (fun _ => hτ Fin.castSucc_lt_succ) hd T hT Z X hX L hL

end HalfSpaceKPZ.Polymer
