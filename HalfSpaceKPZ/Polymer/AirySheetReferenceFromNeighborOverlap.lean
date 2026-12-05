module

public import HalfSpaceKPZ.Polymer.BrownianRectangleCanonicalClockBounds
public import HalfSpaceKPZ.Polymer.BrownianRectangleClockCoalescence

/-! # A geometric Airy reference from overlapping brackets of neighboring clocks -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- It is enough to bound the canonical paths by two neighboring source
families and find one occupied interval common to the entire bracket. This
gives the exact eventual identity without convergence of either canonical
clock vector. The premise concerns only the actual Brownian clock limits. -/
theorem airySheetReferenceCoupling_of_brownianRectangle_neighbor_overlap
    (hOverlap : ∀ (d : ℕ → ℕ), StrictMono d →
      ∀ (ν : ProbabilityMeasure
        ((RectangleRankedPaths × RectangleSheetPaths) × (BrownianRectangleRationalQuery → ℕ → ℝ))),
      Tendsto (fun n ↦ (standardBrownianRectangleJointLaw (d n)).map (fun p ↦ (p,
        fun i : BrownianRectangleRationalQuery ↦ brownianRectangleRightmostClocks
          i.1.val i.2 (d n) p.1))) atTop (𝓝 ν) →
      ∀ᵐ p ∂ν.toMeasure, ∀ (x : {q : ℚ // 0 < q}) (y z : ℚ), y ≤ z →
        ∃ (a b : {q : ℚ // 0 < q}), a.val ≤ x.val ∧ x.val ≤ b.val ∧
          (∀ᶠ n : ℕ in atTop,
            max (p.2 (a,y) (n+1)) (p.2 (a,z) (n+1)) < airySheetLastPassageStart x.val n ∧
            airySheetLastPassageStart x.val n < min (p.2 (b,y) (n+1)) (p.2 (b,z) (n+1))) ∧
          ∃ k : ℕ, max (p.2 (b,y) (k+1)) (p.2 (b,z) (k+1)) <
            min (p.2 (a,y) k) (p.2 (a,z) k)) : AirySheetReferenceCoupling := by
  obtain ⟨u,π,hu,hπ,hRank,hPoints,_⟩ := exists_subseq_standardBrownianRectangleJointLaw
  let s (i : BrownianRectangleRationalQuery) : ℝ := i.1.val
  let t (i : BrownianRectangleRationalQuery) : ℝ := i.2
  have hs (i : BrownianRectangleRationalQuery) : 0 < s i := by
    unfold s
    exact_mod_cast i.1.property
  obtain ⟨v,ν,hv,hν,hProj,hGeo⟩ := exists_subseq_standardBrownianRectangleGeodesicJointLaw
    s t hs hu.tendsto_atTop hπ
  have hπRank : π.toMeasure.map Prod.fst = parabolicAiryRankedPathLaw := by
    rw [← ProbabilityMeasure.toMeasure_map, hRank]
    rfl
  have hProj' : ν.toMeasure.map Prod.fst = π.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hProj]
  have hνRank : ν.toMeasure.map (Prod.fst ∘ Prod.fst) = parabolicAiryRankedPathLaw := by
    rw [← Measure.map_map measurable_fst measurable_fst, hProj', hπRank]
  let d := u ∘ v
  have hd : StrictMono d := hu.comp hv
  have hClock := hOverlap d hd ν hν
  have hMono := ae_brownianRectangleRightmostClocks_mono_sources_of_limit s t d hν
  have hPres : MeasurePreserving Prod.fst ν.toMeasure π.toMeasure := ⟨measurable_fst,hProj'⟩
  have hTop := hPres.quasiMeasurePreserving.ae
    (ae_standardBrownianRectangleJointLaw_limit_zeroSource hu.tendsto_atTop hπ)
  have hOne (a b x : {q : ℚ // 0 < q}) (y : ℚ) (k r : ℕ) : ∀ᵐ p ∂ν.toMeasure,
      airySheetLastPassageStart x.val k ≤ (y:ℝ) → r ≤ k+1 →
      p.2 (a,y) (k+1) < airySheetLastPassageStart x.val k →
      airySheetLastPassageStart x.val k < p.2 (b,y) (k+1) →
        p.2 (a,y) r ≤ lineEnsembleReverseJumpTimes k (rightmostAiryFiniteGeodesic x.val y k p.1.1) r ∧
        lineEnsembleReverseJumpTimes k (rightmostAiryFiniteGeodesic x.val y k p.1.1) r ≤ p.2 (b,y) r := by
    by_cases h : airySheetLastPassageStart x.val k ≤ (y:ℝ) ∧ r ≤ k+1
    · exact (ae_brownianRectangleClock_bounds_canonical_of_limit s t hd.tendsto_atTop hν hνRank
        (a,y) (b,y) x y rfl rfl k r h.2 h.1).mono fun _ hp _ _ ↦ hp
    · exact ae_of_all _ fun _ h₁ h₂ ↦ (h ⟨h₁,h₂⟩).elim
  have hAll := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hOne a b x y k)
  refine ⟨π, hπRank, ?_, fun x y ↦ ?_⟩
  · rw [← hProj', ae_map_iff measurable_fst.aemeasurable isMeasurableSet_airySheetLastPassagePairs]
    filter_upwards [hTop,hClock,hMono,hGeo,hAll] with p hTop hClock hMono hGeo hAll
    refine ⟨hTop, fun x y z ↦ ?_⟩
    have hInc (y z : ℚ) (hyz : y ≤ z) : ∀ᶠ n in atTop,
        airySheetLastPassageIncrement p.1.1 x.val y z n = landscapeRowIncrement p.1.2 x.val y z := by
      obtain ⟨a,b,ha,hb,hCut,k,hk⟩ := hClock x y z hyz
      have ha' : (a.val:ℝ) ≤ (x.val:ℝ) := by exact_mod_cast ha
      have hb' : (x.val:ℝ) ≤ (b.val:ℝ) := by exact_mod_cast hb
      have hOrd : (y:ℝ) ≤ (z:ℝ) := by exact_mod_cast hyz
      have hStart := (tendsto_airySheetLastPassageStart_atBot (hs (x,y))).eventually_le_atBot (y:ℝ)
      obtain ⟨w,hw,hStable⟩ := airySheetLastPassageIncrement_stabilizes_of_neighbor_clock_overlap
        p.1.1 (hs (x,y)) hOrd
        (hCut.and hStart |>.mono fun n hn r hr ↦ hAll a b x y n r hn.2 hr
          ((le_max_left _ _).trans_lt hn.1.1) (hn.1.2.trans_le (min_le_left _ _)))
        (hCut.and hStart |>.mono fun n hn r hr ↦ hAll a b x z n r (hn.2.trans hOrd) hr
          ((le_max_right _ _).trans_lt hn.1.1) (hn.1.2.trans_le (min_le_right _ _))) k hk
      have hy₁ : p.2 (x,y) (k+1) < w :=
        ((hMono (x,y) (b,y) hb' rfl (k+1)).trans (le_max_left _ _)).trans_lt hw.1
      have hz₁ : p.2 (x,z) (k+1) < w :=
        ((hMono (x,z) (b,z) hb' rfl (k+1)).trans (le_max_right _ _)).trans_lt hw.1
      have hy₂ : w < p.2 (x,y) k :=
        (hw.2.trans_le (min_le_left _ _)).trans_le (hMono (a,y) (x,y) ha' rfl k)
      have hz₂ : w < p.2 (x,z) k :=
        (hw.2.trans_le (min_le_right _ _)).trans_le (hMono (a,z) (x,z) ha' rfl k)
      have hD := hGeo.2 (x,y) (x,z) rfl hOrd k
      have hVal := landscapeRowIncrement_eq_of_geodesic_occupied_point (hGeo.1 (x,y)) (hGeo.1 (x,z))
        hOrd k ⟨hy₁.le,hy₂.le⟩ ⟨hz₁,hz₂.le⟩ hD.1 hD.2
      exact hStable.mono fun _ h ↦ h.trans hVal.symm
    by_cases hyz : y ≤ z
    · exact hInc y z hyz
    · filter_upwards [hInc z y (le_of_not_ge hyz)] with n hn
      simp only [airySheetLastPassageIncrement, landscapeRowIncrement] at hn ⊢
      linarith only [hn]
  · rw [Measure.map_map ((ContinuousMap.measurable_eval ((x.val:ℝ),y)).add_const _) measurable_snd]
    exact hPoints x.val y

end HalfSpaceKPZ.Polymer
