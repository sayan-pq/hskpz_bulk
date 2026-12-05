module

public import HalfSpaceKPZ.Polymer.FiniteRankWindowLaws
import Mathlib.Data.Finset.Filter

/-! # Joint grids with endpoints observed in the exterior -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

abbrev FiniteRankOutsideTime (a : ℝ) (T : ℝ≥0) := (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ)

@[expose] def finiteRankOutsideLeft (a : ℝ) (T : ℝ≥0) : FiniteRankOutsideTime a T := ⟨a,Or.inl le_rfl⟩

@[expose] def finiteRankOutsideRight (a : ℝ) (T : ℝ≥0) : FiniteRankOutsideTime a T :=
  ⟨a+(T:ℝ),Or.inr le_rfl⟩

@[expose] def finiteRankWindowLeft (T : ℝ≥0) : (Iic T : Set ℝ≥0) := ⟨0,show (0:ℝ≥0) ≤ T from zero_le⟩

@[expose] def finiteRankWindowRight (T : ℝ≥0) : (Iic T : Set ℝ≥0) := ⟨T,le_rfl⟩

/-- The two observations use the same configurations at the boundary. -/
@[expose] def FiniteRankWindowPinned {n : ℕ} {a : ℝ} {T : ℝ≥0}
    (p : FiniteRankOutside n a T × FiniteRankWindow n T) : Prop :=
  (∀ i, p.2 (i,finiteRankWindowLeft T) = p.1 (i,finiteRankOutsideLeft a T)) ∧
    (∀ i, p.2 (i,finiteRankWindowRight T) = p.1 (i,finiteRankOutsideRight a T))

theorem finiteRankWindowPinned_readout {n : ℕ} (a : ℝ) (T : ℝ≥0) (f : C(Fin n × ℝ,ℝ)) :
    FiniteRankWindowPinned (finiteRankOutside n a T f,finiteRankWindow n a T f) := by
  constructor
  · intro i
    change f (i,a+((0:ℝ≥0):ℝ)) = f (i,a)
    simp only [NNReal.coe_zero,add_zero]
  · intro i
    rfl

/-- When the interior has the observed boundary values, its open-window
grids and the augmented exterior grids determine the whole joint law. -/
theorem measure_eq_of_map_finiteRankInteriorGrid_eq {n : ℕ} {a : ℝ} {T : ℝ≥0}
    {μ ν : Measure (FiniteRankOutside n a T × FiniteRankWindow n T)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, FiniteRankWindowPinned p) (hν : ∀ᵐ p ∂ν, FiniteRankWindowPinned p)
    (h : ∀ (S : Finset (FiniteRankOutsideTime a T)) (U : Finset (Iic T : Set ℝ≥0)),
      finiteRankOutsideLeft a T ∈ S → finiteRankOutsideRight a T ∈ S →
      (∀ t ∈ U, 0 < t.val ∧ t.val < T) →
      μ.map (finiteRankWindowGrid S U) = ν.map (finiteRankWindowGrid S U)) : μ = ν := by
  classical
  apply measure_eq_of_map_finiteRankWindowGrid_eq
  intro S U
  let L := finiteRankOutsideLeft a T
  let R := finiteRankOutsideRight a T
  let S' := insert L (insert R S)
  let U' := U.filter (fun t ↦ 0 < t.val ∧ t.val < T)
  have hL : L ∈ S' := Finset.mem_insert_self _ _
  have hR : R ∈ S' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hU' (t : _) (ht : t ∈ U') : 0 < t.val ∧ t.val < T := (Finset.mem_filter.mp ht).2
  let F (q : (S' → Fin n → ℝ) × (U' → Fin n → ℝ)) : (S → Fin n → ℝ) × (U → Fin n → ℝ) :=
    (fun s ↦ q.1 ⟨s.val,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem s.property)⟩,
      fun t ↦ if ht : 0 < t.val.val ∧ t.val.val < T then q.2 ⟨t.val,Finset.mem_filter.mpr ⟨t.property,ht⟩⟩
        else if t.val.val = 0 then q.1 ⟨L,hL⟩ else q.1 ⟨R,hR⟩)
  have mF : Measurable F := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro s
      exact (measurable_pi_apply (⟨s.val,Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem s.property)⟩ : S')).comp measurable_fst
    · apply Measurable.of_eval
      intro t
      change Measurable (fun q : (S' → Fin n → ℝ) × (U' → Fin n → ℝ) ↦
        if ht : 0 < t.val.val ∧ t.val.val < T then
          q.2 ⟨t.val,Finset.mem_filter.mpr ⟨t.property,ht⟩⟩
        else if t.val.val = 0 then q.1 ⟨L,hL⟩ else q.1 ⟨R,hR⟩)
      split_ifs
      · exact (measurable_pi_apply (⟨t.val,Finset.mem_filter.mpr ⟨t.property,by assumption⟩⟩ : U')).comp measurable_snd
      · exact (measurable_pi_apply (⟨L,hL⟩ : S')).comp measurable_fst
      · exact (measurable_pi_apply (⟨R,hR⟩ : S')).comp measurable_fst
  have hRead (p : FiniteRankOutside n a T × FiniteRankWindow n T) (hp : FiniteRankWindowPinned p) :
      finiteRankWindowGrid S U p = F (finiteRankWindowGrid S' U' p) := by
    apply Prod.ext
    · rfl
    funext t i
    change p.2 (i,t.val) = (if ht : 0 < t.val.val ∧ t.val.val < T then
      (finiteRankWindowGrid S' U' p).2 ⟨t.val,Finset.mem_filter.mpr ⟨t.property,ht⟩⟩
      else if t.val.val = 0 then (finiteRankWindowGrid S' U' p).1 ⟨L,hL⟩
        else (finiteRankWindowGrid S' U' p).1 ⟨R,hR⟩) i
    split_ifs with ht hz
    · rfl
    · have ht' : t.val = finiteRankWindowLeft T := Subtype.ext hz
      rw [ht']
      exact hp.1 i
    · have ht' : t.val = finiteRankWindowRight T := Subtype.ext
        (le_antisymm t.val.property (le_of_not_gt (fun hlt ↦ ht ⟨pos_of_ne_zero hz,hlt⟩)))
      rw [ht']
      exact hp.2 i
  rw [Measure.map_congr (hμ.mono hRead),Measure.map_congr (hν.mono hRead)]
  change μ.map (F ∘ finiteRankWindowGrid S' U') = ν.map (F ∘ finiteRankWindowGrid S' U')
  rw [← Measure.map_map mF (measurable_finiteRankWindowGrid S' U'),
    ← Measure.map_map mF (measurable_finiteRankWindowGrid S' U'),h S' U' hL hR hU']

end HalfSpaceKPZ.Polymer
