module

public import HalfSpaceKPZ.Polymer.BrownianRectangleGeodesicCoupling
public import HalfSpaceKPZ.Polymer.AiryGeodesicStabilization
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetFromAiryReference

/-! # Identifying Brownian rectangle sheet increments at a shared occupied point -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem lastPassage_eq_of_infiniteGeodesic_occupied_point
    {f : ℕ → C(ℝ,ℝ)} {c : ℕ → ℝ} {y u : ℝ} (hG : IsInfiniteLineEnsembleGeodesic f 0 y c)
    (k : ℕ) (hIn : c (k+1) ≤ u) (hOut : u ≤ c k) :
    lineEnsembleLastPassage f 0 k (c (k+1)) y =
      lineEnsembleLastPassage f k 0 (c (k+1)) u + lineEnsembleLastPassage f 0 k u y := by
  obtain ⟨hPath,hMax⟩ := hG.2.2 k
  have he := lineEnsembleLastPassage_eq_of_geodesic_occupied_point f 0 k 0 hPath hMax
    (by simpa [lineEnsembleSuffixFromReverse] using hIn)
    (by simpa [lineEnsembleSuffixFromReverse] using hOut)
  simpa only [Nat.zero_add,Nat.add_zero] using he

/-- At a common point interior to the two limiting occupied intervals, the
Brownian rectangle clock bracket fixes the sheet increment as a finite suffix. -/
theorem landscapeRowIncrement_eq_of_geodesic_occupied_point
    {f : ℕ → C(ℝ,ℝ)} {c d : ℕ → ℝ} {y z u D : ℝ}
    (hC : IsInfiniteLineEnsembleGeodesic f 0 y c)
    (hD : IsInfiniteLineEnsembleGeodesic f 0 z d)
    (hyz : y ≤ z) (k : ℕ)
    (hc : u ∈ Icc (c (k+1)) (c k)) (hd : d (k+1) < u ∧ u ≤ d k)
    (hLower : lineEnsembleLastPassage f 0 k (c (k+1)) z -
      lineEnsembleLastPassage f 0 k (c (k+1)) y ≤ D)
    (hUpper : d (k+1) < y → D ≤ lineEnsembleLastPassage f 0 k (d (k+1)) z -
      lineEnsembleLastPassage f 0 k (d (k+1)) y) :
    D = lineEnsembleLastPassage f 0 k u z - lineEnsembleLastPassage f 0 k u y := by
  have huy : u ≤ y := hc.2.trans ((hC.2.1 (Nat.zero_le k)).trans_eq hC.1)
  have h₁ := lastPassage_eq_of_infiniteGeodesic_occupied_point hC k hc.1 hc.2
  have h₂ := lastPassage_eq_of_infiniteGeodesic_occupied_point hD k hd.1.le hd.2
  have h₃ := lineEnsembleLastPassage_through_point_le f 0 k 0 hc.1 (huy.trans hyz)
  have h₄ := lineEnsembleLastPassage_through_point_le f 0 k 0 hd.1.le huy
  simp only [Nat.zero_add,Nat.add_zero] at h₃ h₄
  have h₅ := hUpper (hd.1.trans_le huy)
  linarith only [h₁,h₂,h₃,h₄,h₅,hLower]

/-- A common interior occupied point identifies the limiting rectangle increment
with the eventual canonical finite increment when the canonical clocks converge
to the two corresponding rectangle clocks. -/
theorem airySheetLastPassageIncrement_eventually_eq_of_clock_matching
    (f : ℕ → C(ℝ,ℝ)) {x y z D : ℝ} (hx : 0 < x) (hyz : y ≤ z)
    {c d : ℕ → ℝ} (hC : IsInfiniteLineEnsembleGeodesic f 0 y c)
    (hD : IsInfiniteLineEnsembleGeodesic f 0 z d)
    (hCY : Tendsto (fun n ↦ lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x y n f))
      atTop (𝓝 c))
    (hCZ : Tendsto (fun n ↦ lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x z n f))
      atTop (𝓝 d))
    (hOverlap : ∃ k : ℕ, max (c (k+1)) (d (k+1)) < min (c k) (d k))
    (hBound : ∀ k : ℕ,
      lineEnsembleLastPassage f 0 k (c (k+1)) z -
          lineEnsembleLastPassage f 0 k (c (k+1)) y ≤ D ∧
      (d (k+1) < y → D ≤ lineEnsembleLastPassage f 0 k (d (k+1)) z -
          lineEnsembleLastPassage f 0 k (d (k+1)) y)) :
    ∀ᶠ n in atTop, airySheetLastPassageIncrement f x y z n = D := by
  obtain ⟨k,hk⟩ := hOverlap
  obtain ⟨u,hIn,hOut⟩ := exists_between hk
  have hc₁ : c (k+1) < u := (le_max_left _ _).trans_lt hIn
  have hd₁ : d (k+1) < u := (le_max_right _ _).trans_lt hIn
  have hc₂ : u < c k := hOut.trans_le (min_le_left _ _)
  have hd₂ : u < d k := hOut.trans_le (min_le_right _ _)
  have hDVal := landscapeRowIncrement_eq_of_geodesic_occupied_point hC hD hyz k
    ⟨hc₁.le,hc₂.le⟩ ⟨hd₁,hd₂.le⟩ (hBound k).1 (hBound k).2
  rw [hDVal]
  apply airySheetLastPassageIncrement_stabilizes_of_geodesic_shared_point x y z u k
  have hDepth : Tendsto (fun l : ℕ ↦ k+l) atTop atTop :=
    tendsto_atTop_mono (fun l ↦ Nat.le_add_left l k) tendsto_id
  have hStart := hDepth.eventually ((tendsto_airySheetLastPassageStart_atBot hx).eventually_le_atBot y)
  filter_upwards [hStart,eventually_occupied_of_tendsto_reverseJumpTimes _ hCY k hc₁ hc₂,
    eventually_occupied_of_tendsto_reverseJumpTimes _ hCZ k hd₁ hd₂] with l hl hp hq
  have hY := (isGreatest_rightmostAiryFiniteGeodesic x y (k+l) f hl).1
  have hZ := (isGreatest_rightmostAiryFiniteGeodesic x z (k+l) f (hl.trans hyz)).1
  exact ⟨_,hY.1,_,hZ.1,hY.2,hZ.2,hp.1,hp.2,hq.1,hq.2⟩

/-- The source and terminal indices used for the countable Airy-sheet identities. -/
abbrev BrownianRectangleRationalQuery := {q : ℚ // 0 < q} × ℚ

/-- The Brownian rectangle clock limit suffices to construct the geometric
reference if the rightmost characteristic Airy clocks converge to it and
each pair of resulting paths at the same source has an interior overlap. -/
theorem airySheetReferenceCoupling_of_brownianRectangle_clock_matching
    (hMatch : ∀ (d : ℕ → ℕ), StrictMono d →
      ∀ (ν : ProbabilityMeasure
        ((RectangleRankedPaths × RectangleSheetPaths) × (BrownianRectangleRationalQuery → ℕ → ℝ))),
      Tendsto (fun n ↦ (standardBrownianRectangleJointLaw (d n)).map (fun p ↦ (p,
        fun i : BrownianRectangleRationalQuery ↦ brownianRectangleRightmostClocks
          i.1.val i.2 (d n) p.1))) atTop (𝓝 ν) →
      ∀ᵐ p ∂ν.toMeasure,
        (∀ i : BrownianRectangleRationalQuery,
          Tendsto (fun n ↦ lineEnsembleReverseJumpTimes n
            (rightmostAiryFiniteGeodesic i.1.val i.2 n p.1.1)) atTop (𝓝 (p.2 i))) ∧
        ∀ (x : {q : ℚ // 0 < q}) (y z : ℚ), y ≤ z →
          ∃ k : ℕ, max (p.2 (x,y) (k+1)) (p.2 (x,z) (k+1)) <
            min (p.2 (x,y) k) (p.2 (x,z) k)) :
    AirySheetReferenceCoupling := by
  obtain ⟨u,π,hu,hπ,hRank,hPoints,_⟩ := exists_subseq_standardBrownianRectangleJointLaw
  let x (i : BrownianRectangleRationalQuery) : ℝ := i.1.val
  let y (i : BrownianRectangleRationalQuery) : ℝ := i.2
  have hx (i : BrownianRectangleRationalQuery) : 0 < x i := by
    unfold x
    exact_mod_cast i.1.property
  obtain ⟨v,ν,hv,hν,hProj,hGeo⟩ := exists_subseq_standardBrownianRectangleGeodesicJointLaw
    x y hx hu.tendsto_atTop hπ
  have hC := hMatch (u ∘ v) (hu.comp hv) ν hν
  have hπRank : π.toMeasure.map Prod.fst = parabolicAiryRankedPathLaw := by
    rw [← ProbabilityMeasure.toMeasure_map,hRank]
    rfl
  refine ⟨π,hπRank,?_,?_⟩
  · have hProj' : ν.toMeasure.map Prod.fst = π.toMeasure := by
      rw [← ProbabilityMeasure.toMeasure_map,hProj]
    rw [← hProj',ae_map_iff measurable_fst.aemeasurable isMeasurableSet_airySheetLastPassagePairs]
    have hTop := ae_standardBrownianRectangleJointLaw_limit_zeroSource hu.tendsto_atTop hπ
    have hTop' := (show MeasurePreserving Prod.fst ν.toMeasure π.toMeasure from
      ⟨measurable_fst,hProj'⟩).quasiMeasurePreserving.ae hTop
    filter_upwards [hTop',hGeo,hC] with p ht hp hc
    refine ⟨ht,fun a b c ↦ ?_⟩
    have hEq (b c : ℚ) (hbc : b ≤ c) : ∀ᶠ n in atTop,
        airySheetLastPassageIncrement p.1.1 a.val b c n = landscapeRowIncrement p.1.2 a.val b c :=
      airySheetLastPassageIncrement_eventually_eq_of_clock_matching p.1.1 (hx (a,b))
        (by exact_mod_cast hbc) (hp.1 (a,b)) (hp.1 (a,c)) (hc.1 (a,b)) (hc.1 (a,c))
        (hc.2 a b c hbc) (hp.2 (a,b) (a,c) rfl (by change (b:ℝ) ≤ (c:ℝ); exact_mod_cast hbc))
    by_cases hbc : b ≤ c
    · exact hEq b c hbc
    · filter_upwards [hEq c b (le_of_not_ge hbc)] with n hn
      simp only [airySheetLastPassageIncrement,landscapeRowIncrement] at hn ⊢
      linarith only [hn]
  · intro x y
    rw [Measure.map_map ((ContinuousMap.measurable_eval ((x.val:ℝ),y)).add_const _) measurable_snd]
    exact hPoints x.val y

end HalfSpaceKPZ.Polymer
