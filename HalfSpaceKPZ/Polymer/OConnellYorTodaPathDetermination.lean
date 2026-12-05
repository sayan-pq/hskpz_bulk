module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedSoftGibbs
import HalfSpaceKPZ.Probability.PathProductLaws
public import HalfSpaceKPZ.Polymer.FiniteRankWindowInteriorGrids
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Finite grids determine the joint exterior and window law -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
private instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

private instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYRankedOutsideTime a T) :=
  ((isClosed_le continuous_subtypeVal continuous_const).union
    (isClosed_le continuous_const continuous_subtypeVal)).locallyCompactSpace

private def oyPackRanks {D : Type*} [TopologicalSpace D] [LocallyCompactSpace D]
    [SecondCountableTopology D] (n : ℕ) : (Fin (n+1) → C(D,ℝ)) ≃ᵐ C(Fin (n+1) × D,ℝ) where
  toFun f := ⟨fun p ↦ f p.1 p.2,
    (((continuous_of_discreteTopology : Continuous f).comp continuous_fst).eval continuous_snd)⟩
  invFun f i := f.comp ⟨fun t ↦ (i,t),continuous_const.prodMk continuous_id⟩
  left_inv _ := funext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
  right_inv _ := ContinuousMap.ext fun _ ↦ rfl
  measurable_toFun := ContinuousMap.measurable_iff_eval.mpr fun z ↦
    (ContinuousMap.measurable_eval z.2).comp (measurable_pi_apply z.1)
  measurable_invFun := Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦
    ContinuousMap.measurable_eval (i,t)

abbrev OYRankedWindowPair (n : ℕ) (a : ℝ) (T : ℝ≥0) :=
  OYRankedOutside n a T × (Fin (n+1) → C(Iic T,ℝ))

/-- Evaluate selected exterior and interior times at every rank. -/
@[expose] def oyRankedWindowGrid {n : ℕ} {a : ℝ} {T : ℝ≥0}
    (S : Finset (OYRankedOutsideTime a T)) (U : Finset (Iic T : Set ℝ≥0))
    (p : OYRankedWindowPair n a T) : (S → Fin (n+1) → ℝ) × (U → Fin (n+1) → ℝ) :=
  (fun s i ↦ p.1 i s.val,fun t i ↦ p.2 i t.val)

theorem measurable_oyRankedWindowGrid {n : ℕ} {a : ℝ} {T : ℝ≥0}
    (S : Finset (OYRankedOutsideTime a T)) (U : Finset (Iic T : Set ℝ≥0)) :
    Measurable (oyRankedWindowGrid (n := n) S U) := by
  unfold oyRankedWindowGrid
  have mOut (s : S) (i : Fin (n+1)) :
      Measurable (fun p : OYRankedWindowPair n a T ↦ p.1 i s.val) :=
    (ContinuousMap.measurable_eval s.val).comp ((measurable_pi_apply i).comp measurable_fst)
  have mIn (u : U) (i : Fin (n+1)) :
      Measurable (fun p : OYRankedWindowPair n a T ↦ p.2 i u.val) :=
    (ContinuousMap.measurable_eval u.val).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (Measurable.of_eval fun s ↦ Measurable.of_eval (mOut s)).prodMk
    (Measurable.of_eval fun u ↦ Measurable.of_eval (mIn u))

theorem measure_eq_of_map_oyRankedWindowGrid_eq {n : ℕ} {a : ℝ} {T : ℝ≥0}
    {μ ν : Measure (OYRankedWindowPair n a T)} [IsFiniteMeasure μ]
    (h : ∀ S U, μ.map (oyRankedWindowGrid S U) = ν.map (oyRankedWindowGrid S U)) : μ = ν := by
  classical
  let D := Fin (n+1) × OYRankedOutsideTime a T
  let E := Fin (n+1) × (Iic T : Set ℝ≥0)
  let P : OYRankedWindowPair n a T ≃ᵐ (C(D,ℝ) × C(E,ℝ)) :=
    (oyPackRanks n).prodCongr (oyPackRanks n)
  let _ : IsFiniteMeasure (μ.map P) := μ.isFiniteMeasure_map _
  apply MeasurableEmbedding.map_injective P.measurableEmbedding
  apply measure_eq_of_map_finset_pathPairEvaluation_eq
  intro R V
  let S := R.image Prod.snd
  let U := V.image Prod.snd
  let F (q : (S → Fin (n+1) → ℝ) × (U → Fin (n+1) → ℝ)) : (R → ℝ) × (V → ℝ) :=
    (fun r ↦ q.1 ⟨r.val.2,Finset.mem_image_of_mem Prod.snd r.property⟩ r.val.1,
      fun v ↦ q.2 ⟨v.val.2,Finset.mem_image_of_mem Prod.snd v.property⟩ v.val.1)
  have mF : Measurable F :=
    (Measurable.of_eval fun r ↦ (measurable_pi_apply r.val.1).comp
      ((measurable_pi_apply (⟨r.val.2,Finset.mem_image_of_mem Prod.snd r.property⟩ : S)).comp measurable_fst)).prodMk
      (Measurable.of_eval fun v ↦ (measurable_pi_apply v.val.1).comp
        ((measurable_pi_apply (⟨v.val.2,Finset.mem_image_of_mem Prod.snd v.property⟩ : U)).comp measurable_snd))
  have mP' : Measurable (fun p : C(D,ℝ) × C(E,ℝ) ↦ (R.restrict (⇑p.1),V.restrict (⇑p.2))) :=
    (Measurable.of_eval fun r : R ↦ (ContinuousMap.measurable_eval r.val).comp measurable_fst).prodMk
      (Measurable.of_eval fun v : V ↦ (ContinuousMap.measurable_eval v.val).comp measurable_snd)
  rw [Measure.map_map mP' P.measurable,Measure.map_map mP' P.measurable]
  change μ.map (F ∘ oyRankedWindowGrid S U) = ν.map (F ∘ oyRankedWindowGrid S U)
  rw [← Measure.map_map mF (measurable_oyRankedWindowGrid S U),
    ← Measure.map_map mF (measurable_oyRankedWindowGrid S U),h S U]

@[expose] def oyRankedLeftEndpoint (a : ℝ) (ha : 0 < a) (T : ℝ≥0) : OYRankedOutsideTime a T :=
  ⟨⟨a,ha⟩,Or.inl le_rfl⟩

@[expose] def oyRankedRightEndpoint (a : ℝ) (ha : 0 < a) (T : ℝ≥0) : OYRankedOutsideTime a T :=
  ⟨⟨a+(T:ℝ),add_pos_of_pos_of_nonneg ha T.property⟩,Or.inr le_rfl⟩

/-- The interval endpoints are seen both in the exterior and in the
compact window and have the same path values. -/
@[expose] def OyRankedWindowPinned {n : ℕ} {a : ℝ} {T : ℝ≥0} (ha : 0 < a) (p : OYRankedWindowPair n a T) : Prop :=
  (∀ i, p.2 i (finiteRankWindowLeft T) = p.1 i (oyRankedLeftEndpoint a ha T)) ∧
    (∀ i, p.2 i (finiteRankWindowRight T) = p.1 i (oyRankedRightEndpoint a ha T))

theorem measurableSet_oyRankedWindowPinned {n : ℕ} {a : ℝ} {T : ℝ≥0} (ha : 0 < a) :
    MeasurableSet {p : OYRankedWindowPair n a T | OyRankedWindowPinned ha p} := by
  change MeasurableSet
    ({p : OYRankedWindowPair n a T | ∀ i, p.2 i (finiteRankWindowLeft T) = p.1 i (oyRankedLeftEndpoint a ha T)}
      ∩ {p : OYRankedWindowPair n a T | ∀ i, p.2 i (finiteRankWindowRight T) = p.1 i (oyRankedRightEndpoint a ha T)})
  simp only [Set.ofPred_forall]
  have mOut (i : Fin (n+1)) (u : OYRankedOutsideTime a T) :
      Measurable (fun p : OYRankedWindowPair n a T ↦ p.1 i u) :=
    (ContinuousMap.measurable_eval u).comp ((measurable_pi_apply i).comp measurable_fst)
  have mIn (i : Fin (n+1)) (u : Iic T) :
      Measurable (fun p : OYRankedWindowPair n a T ↦ p.2 i u) :=
    (ContinuousMap.measurable_eval u).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
    (mIn i (finiteRankWindowLeft T)) (mOut i (oyRankedLeftEndpoint a ha T))).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
        (mIn i (finiteRankWindowRight T)) (mOut i (oyRankedRightEndpoint a ha T)))

/-- Exterior grids containing both endpoints and strictly interior
grids already determine a pinned law. -/
theorem measure_eq_of_map_oyRankedWindowInteriorGrid_eq {n : ℕ} {a : ℝ} {T : ℝ≥0} (ha : 0 < a)
    {μ ν : Measure (OYRankedWindowPair n a T)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, OyRankedWindowPinned ha p) (hν : ∀ᵐ p ∂ν, OyRankedWindowPinned ha p)
    (h : ∀ (S : Finset (OYRankedOutsideTime a T)) (U : Finset (Iic T : Set ℝ≥0)),
      oyRankedLeftEndpoint a ha T ∈ S → oyRankedRightEndpoint a ha T ∈ S →
      (∀ t ∈ U, t.val ∈ Ioo 0 T) →
      μ.map (oyRankedWindowGrid S U) = ν.map (oyRankedWindowGrid S U)) : μ = ν := by
  classical
  apply measure_eq_of_map_oyRankedWindowGrid_eq
  intro S U
  let L := oyRankedLeftEndpoint a ha T
  let R := oyRankedRightEndpoint a ha T
  let S' := insert L (insert R S)
  let U' := U.filter (fun t ↦ t.val ∈ Ioo 0 T)
  have hL : L ∈ S' := Finset.mem_insert_self _ _
  have hR : R ∈ S' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let F (q : (S' → Fin (n+1) → ℝ) × (U' → Fin (n+1) → ℝ)) : (S → Fin (n+1) → ℝ) × (U → Fin (n+1) → ℝ) :=
    (fun s ↦ q.1 ⟨s.val,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem s.property)⟩,
      fun t ↦ if ht : t.val.val ∈ Ioo 0 T then q.2 ⟨t.val,Finset.mem_filter.mpr ⟨t.property,ht⟩⟩
        else if t.val.val = 0 then q.1 ⟨L,hL⟩ else q.1 ⟨R,hR⟩)
  have mF : Measurable F := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun s ↦ (measurable_pi_apply
        (⟨s.val,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem s.property)⟩ : S')).comp measurable_fst
    · apply Measurable.of_eval
      intro t
      change Measurable (fun q : (S' → Fin (n+1) → ℝ) × (U' → Fin (n+1) → ℝ) ↦
        if ht : t.val.val ∈ Ioo 0 T then
          q.2 ⟨t.val,Finset.mem_filter.mpr ⟨t.property,ht⟩⟩
        else if t.val.val = 0 then q.1 ⟨L,hL⟩ else q.1 ⟨R,hR⟩)
      split_ifs
      · exact (measurable_pi_apply (⟨t.val,Finset.mem_filter.mpr ⟨t.property,by assumption⟩⟩ : U')).comp measurable_snd
      · exact (measurable_pi_apply (⟨L,hL⟩ : S')).comp measurable_fst
      · exact (measurable_pi_apply (⟨R,hR⟩ : S')).comp measurable_fst
  have hRead (p : OYRankedWindowPair n a T) (hp : OyRankedWindowPinned ha p) :
      oyRankedWindowGrid S U p = F (oyRankedWindowGrid S' U' p) := by
    apply Prod.ext
    · rfl
    funext t i
    change p.2 i t.val = (if ht : t.val.val ∈ Ioo 0 T then
      (oyRankedWindowGrid S' U' p).2 ⟨t.val,Finset.mem_filter.mpr ⟨t.property,ht⟩⟩
      else if t.val.val = 0 then (oyRankedWindowGrid S' U' p).1 ⟨L,hL⟩
      else (oyRankedWindowGrid S' U' p).1 ⟨R,hR⟩) i
    split_ifs with ht hz
    · rfl
    · have ht' : t.val = finiteRankWindowLeft T := Subtype.ext hz
      rw [ht']
      exact hp.1 i
    · have ht' : t.val = finiteRankWindowRight T := Subtype.ext
        (le_antisymm t.val.property (le_of_not_gt fun hlt ↦ ht ⟨pos_of_ne_zero hz,hlt⟩))
      rw [ht']
      exact hp.2 i
  rw [Measure.map_congr (hμ.mono hRead),Measure.map_congr (hν.mono hRead)]
  change μ.map (F ∘ oyRankedWindowGrid S' U') = ν.map (F ∘ oyRankedWindowGrid S' U')
  rw [← Measure.map_map mF (measurable_oyRankedWindowGrid S' U'),
    ← Measure.map_map mF (measurable_oyRankedWindowGrid S' U'),
    h S' U' hL hR (fun t ht ↦ (Finset.mem_filter.mp ht).2)]

end HalfSpaceKPZ.Polymer
