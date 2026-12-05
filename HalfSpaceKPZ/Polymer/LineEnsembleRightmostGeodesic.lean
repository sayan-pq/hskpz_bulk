module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageOrder
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The measurable rightmost finite last-passage geodesic -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- The optimizing jump vectors for a fixed finite last-passage problem. -/
@[expose] def lineEnsembleGeodesicSet (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t : ℝ) :
    Set (Fin (k+2) → ℝ) :=
  {u | u ∈ lineEnsembleJumpTimes k s t ∧
    lineEnsembleLastPassage f base k s t = lineEnsemblePathWeight f base k u}

theorem isCompact_lineEnsembleGeodesicSet (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t : ℝ) :
    IsCompact (lineEnsembleGeodesicSet f base k s t) :=
  (isCompact_lineEnsembleJumpTimes k s t).inter_right (isClosed_eq continuous_const
    ((continuous_lineEnsemblePathWeight base k).comp (continuous_const.prodMk continuous_id)))

theorem lineEnsembleGeodesicSet_nonempty (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    (lineEnsembleGeodesicSet f base k s t).Nonempty := by
  obtain ⟨u,hu,he,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst
  exact ⟨u,hu,he⟩

private theorem lineEnsembleGeodesicSet_min_max_of_ordered (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) {u v : Fin (k+2) → ℝ}
    (hu : u ∈ lineEnsembleGeodesicSet f base k s₁ t₁) (hv : v ∈ lineEnsembleGeodesicSet f base k s₂ t₂) :
    (fun i ↦ min (u i) (v i)) ∈ lineEnsembleGeodesicSet f base k s₁ t₁ ∧
      (fun i ↦ max (u i) (v i)) ∈ lineEnsembleGeodesicSet f base k s₂ t₂ := by
  have hl : (fun i ↦ min (u i) (v i)) ∈ lineEnsembleJumpTimes k s₁ t₁ :=
    ⟨fun i j hij ↦ min_le_min (hu.1.1 hij) (hv.1.1 hij),by simp only [hu.1.2.1,hv.1.2.1,min_eq_left hs],
      by simp only [hu.1.2.2,hv.1.2.2,min_eq_left ht]⟩
  have hr : (fun i ↦ max (u i) (v i)) ∈ lineEnsembleJumpTimes k s₂ t₂ :=
    ⟨fun i j hij ↦ max_le_max (hu.1.1 hij) (hv.1.1 hij),by simp only [hu.1.2.1,hv.1.2.1,max_eq_right hs],
      by simp only [hu.1.2.2,hv.1.2.2,max_eq_right ht]⟩
  have hL := lineEnsemblePathWeight_le_lastPassage f base k hl
  have hR := lineEnsemblePathWeight_le_lastPassage f base k hr
  have hSum := lineEnsemblePathWeight_min_add_max f base k u v
  rw [← hu.2,← hv.2] at hSum
  exact ⟨⟨hl,by linarith only [hL,hR,hSum]⟩,⟨hr,by linarith only [hL,hR,hSum]⟩⟩

/-- A finite last-passage problem has a single optimizer that is
coordinatewise greater than or equal to every other optimizer. -/
theorem exists_isGreatest_lineEnsembleGeodesicSet (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : s ≤ t) : ∃ u, IsGreatest (lineEnsembleGeodesicSet f base k s t) u := by
  let G := lineEnsembleGeodesicSet f base k s t
  let H (u : Fin (k+2) → ℝ) := ∑ i : Fin (k+2), u i
  have hH : Continuous H := continuous_finsetSum _ fun i _ ↦ continuous_apply i
  obtain ⟨u,hu,_,hU⟩ := (isCompact_lineEnsembleGeodesicSet f base k s t).exists_sSup_image_eq_and_ge
    (lineEnsembleGeodesicSet_nonempty f base k hst) hH.continuousOn
  refine ⟨u,hu,?_⟩
  intro v hv i
  by_contra! hvi
  let w (j : Fin (k+2)) := max (u j) (v j)
  have hw : w ∈ G := (lineEnsembleGeodesicSet_min_max_of_ordered f base k le_rfl le_rfl hu hv).2
  have hAll : ∀ j ∈ (Finset.univ : Finset (Fin (k+2))), u j ≤ w j := fun j _ ↦ le_max_left _ _
  have hI : u i < w i := hvi.trans_le (le_max_right _ _)
  exact (Finset.sum_lt_sum hAll ⟨i,Finset.mem_univ _,hI⟩).not_ge (hU w hw)

/-- The rightmost maximizing jump vector. -/
@[expose] def rightmostLineEnsembleGeodesic (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : s ≤ t) : Fin (k+2) → ℝ :=
  (exists_isGreatest_lineEnsembleGeodesicSet f base k hst).choose

theorem isGreatest_rightmostLineEnsembleGeodesic (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    IsGreatest (lineEnsembleGeodesicSet f base k s t) (rightmostLineEnsembleGeodesic f base k hst) :=
  (exists_isGreatest_lineEnsembleGeodesicSet f base k hst).choose_spec

/-- Existence of a maximizing path in a closed set of jump vectors
is a closed condition on the ensemble. -/
theorem isClosed_exists_lineEnsembleGeodesic_mem (base k : ℕ) (s t : ℝ)
    {A : Set (Fin (k+2) → ℝ)} (hA : IsClosed A) :
    IsClosed {f : ℕ → C(ℝ,ℝ) | ∃ u ∈ lineEnsembleGeodesicSet f base k s t, u ∈ A} := by
  let S := lineEnsembleJumpTimes k s t
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_lineEnsembleJumpTimes k s t)
  let P := ℕ → C(ℝ,ℝ)
  let B : Set (P × S) := {p | lineEnsembleLastPassage p.1 base k s t =
    lineEnsemblePathWeight p.1 base k p.2.val ∧ p.2.val ∈ A}
  have hL : Continuous (fun p : P × S ↦ lineEnsembleLastPassage p.1 base k s t) :=
    (continuous_lineEnsembleLastPassage base k).comp (continuous_fst.prodMk
      (continuous_const : Continuous (fun _ : P × S ↦ (s,t))))
  have hW : Continuous (fun p : P × S ↦ lineEnsemblePathWeight p.1 base k p.2.val) :=
    (continuous_lineEnsemblePathWeight base k).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hB : IsClosed B := (isClosed_eq hL hW).inter
    (hA.preimage (continuous_subtypeVal.comp continuous_snd))
  have hE : {f : P | ∃ u ∈ lineEnsembleGeodesicSet f base k s t, u ∈ A} = Prod.fst '' B := by
    ext f
    constructor
    · rintro ⟨u,hu,ha⟩
      exact ⟨(f,⟨u,hu.1⟩),⟨hu.2,ha⟩,rfl⟩
    · rintro ⟨⟨g,u⟩,⟨hE,ha⟩,rfl⟩
      exact ⟨u,⟨u.property,hE⟩,ha⟩
  rw [hE]
  exact isClosedMap_fst_of_compactSpace _ hB

/-- The rightmost finite maximizing clocks are measurable in the ensemble. -/
theorem measurable_rightmostLineEnsembleGeodesic (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ rightmostLineEnsembleGeodesic f base k hst) := by
  let P := ℕ → C(ℝ,ℝ)
  apply Measurable.of_eval
  intro i
  apply measurable_of_Ici
  intro a
  have hPre : (fun f : P ↦ rightmostLineEnsembleGeodesic f base k hst i) ⁻¹' Ici a =
      {f | ∃ u ∈ lineEnsembleGeodesicSet f base k s t, a ≤ u i} := by
    ext f
    constructor
    · intro hf
      exact ⟨_,(isGreatest_rightmostLineEnsembleGeodesic f base k hst).1,hf⟩
    · rintro ⟨u,hu,ha⟩
      exact ha.trans ((isGreatest_rightmostLineEnsembleGeodesic f base k hst).2 hu i)
  rw [hPre]
  exact (isClosed_exists_lineEnsembleGeodesic_mem base k s t
    (isClosed_le (continuous_const (y := a)) (continuous_apply i))).measurableSet

/-- Ordering both endpoints orders the rightmost maximizing jump vectors. -/
theorem rightmostLineEnsembleGeodesic_mono_endpoints (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s₁ s₂ t₁ t₂ : ℝ} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    rightmostLineEnsembleGeodesic f base k h₁ ≤ rightmostLineEnsembleGeodesic f base k h₂ := by
  let u := rightmostLineEnsembleGeodesic f base k h₁
  let v := rightmostLineEnsembleGeodesic f base k h₂
  have hu := isGreatest_rightmostLineEnsembleGeodesic f base k h₁
  have hv := isGreatest_rightmostLineEnsembleGeodesic f base k h₂
  have hM := (lineEnsembleGeodesicSet_min_max_of_ordered f base k hs ht hu.1 hv.1).2
  intro i
  exact (show u i ≤ max (u i) (v i) from le_max_left _ _).trans (hv.2 hM i)

end HalfSpaceKPZ.Polymer
