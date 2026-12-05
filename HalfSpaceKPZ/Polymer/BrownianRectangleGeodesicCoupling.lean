module

public import HalfSpaceKPZ.Polymer.BrownianRectangleClockBrackets
public import HalfSpaceKPZ.Polymer.BrownianRectangleSheetCoupling

/-! # Actual Brownian rectangle sheet limits with optimizing geodesics -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The source and terminal indices used for the countable Airy-sheet identities. -/
abbrev BrownianRectangleRationalQuery := {q : ℚ // 0 < q} × ℚ

set_option maxHeartbeats 800000 in
/-- Any prescribed Brownian rectangle sheet cluster extends to a weak
coupling with the corresponding countably many actual optimizing clocks.
The full finite-suffix inequalities hold on a single event of full measure. -/
theorem exists_subseq_standardBrownianRectangleGeodesicJointLaw
    {I : Type*} [Countable I] (x y : I → ℝ) (hx : ∀ i, 0 < x i)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {ν : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))}
    (hν : Tendsto (standardBrownianRectangleJointLaw ∘ d) atTop (𝓝 ν)) :
    ∃ (v : ℕ → ℕ) (π : ProbabilityMeasure (((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) × (I → ℕ → ℝ))),
      StrictMono v ∧ Tendsto (fun n ↦ (standardBrownianRectangleJointLaw (d (v n))).map (fun p ↦ (p,
        fun i ↦ brownianRectangleRightmostClocks (x i) (y i) (d (v n)) p.1))) atTop (𝓝 π) ∧
      π.map Prod.fst = ν ∧ ∀ᵐ p ∂π.toMeasure,
        (∀ i, IsInfiniteLineEnsembleGeodesic p.1.1 0 (y i) (p.2 i)) ∧
        ∀ i i' : I, x i' = x i → y i ≤ y i' → ∀ j : ℕ,
          let r₁ := p.2 i (j+1)
          let r₂ := p.2 i' (j+1)
          let f := p.1.1
          let D := landscapeRowIncrement p.1.2 (x i) (y i) (y i')
          lineEnsembleLastPassage f 0 j r₁ (y i')-lineEnsembleLastPassage f 0 j r₁ (y i) ≤ D ∧
            (r₂ < y i → D ≤ lineEnsembleLastPassage f 0 j r₂ (y i')-lineEnsembleLastPassage f 0 j r₂ (y i)) := by
  have hTight : IsTightMeasureSet (range fun n ↦ (standardBrownianRectangleJointLaw (d n)).toMeasure) := by
    apply isTightMeasureSet_standardBrownianRectangleJointLaw.subset
    rintro _ ⟨n,rfl⟩
    exact mem_range_self (d n)
  obtain ⟨v,π,hv,hπ,hMargin,hPaths⟩ := exists_subseq_brownianRectangle_geodesicJointLimit x y hx hd
    hν hTight (fun n ↦ standardBrownianRectangleJointLaw_fst (d n))
  refine ⟨v,π,hv,hπ,hMargin,?_⟩
  have hAll (i i' : I) (j : ℕ) : ∀ᵐ p ∂π.toMeasure, x i' = x i → y i ≤ y i' →
      let r₁ := p.2 i (j+1)
      let r₂ := p.2 i' (j+1)
      let f := p.1.1
      let D := landscapeRowIncrement p.1.2 (x i) (y i) (y i')
      lineEnsembleLastPassage f 0 j r₁ (y i')-lineEnsembleLastPassage f 0 j r₁ (y i) ≤ D ∧
        (r₂ < y i → D ≤ lineEnsembleLastPassage f 0 j r₂ (y i')-lineEnsembleLastPassage f 0 j r₂ (y i)) := by
    by_cases h : x i' = x i ∧ y i ≤ y i'
    · exact (ae_standardBrownianRectangle_increment_clock_bounds_of_limit x y (hd.comp hv.tendsto_atTop)
        hπ (fun n a ha ↦ ae_standardBrownianRectangleJointLaw_row (d (v n)) a ha)
        i i' (hx i).le h.1 h.2 j).mono fun _ ht _ _ ↦ ht
    · exact ae_of_all _ fun _ hx hy ↦ (h ⟨hx,hy⟩).elim
  filter_upwards [hPaths,ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun i' ↦ ae_all_iff.mpr (hAll i i')]
    with p hp hB
  exact ⟨hp,fun i i' h₁ h₂ j ↦ hB i i' j h₁ h₂⟩

end HalfSpaceKPZ.Polymer
