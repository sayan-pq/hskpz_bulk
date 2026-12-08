import AggarwalHuang.TallRectangleReferenceSampling

/-!
# Finite nets for the endpoint pairs

The centers are admissible regular profiles. Choosing representatives
in profile space preserves the same uniform tail estimate on their
endpoint measures.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

theorem TallTailApprox.trans {α β : ℝ} {F G H : ℝ → ℝ}
    (hFG : TallTailApprox α F G) (hGH : TallTailApprox β G H) :
    TallTailApprox (α+β) F H := by
  intro z
  have hL := (hGH (z+α)).1
  have hU := (hGH (z-α)).2
  rw [show z+α+β = z+(α+β) by ring] at hL
  rw [show z-α-β = z-(α+β) by ring] at hU
  exact ⟨by linarith only [hL,(hFG z).1],by linarith only [hU,(hFG z).2]⟩

theorem TallTailApprox.mono {α β : ℝ} {F G : ℝ → ℝ}
    (h : TallTailApprox α F G) (hG : Antitone G) (hε : α ≤ β) :
    TallTailApprox β F G := by
  intro z
  have hL := hG (show z+α ≤ z+β by linarith only [hε])
  have hU := hG (show z-β ≤ z-α by linarith only [hε])
  exact ⟨by linarith only [hL,(h z).1,hε],by linarith only [hU,(h z).2,hε]⟩

/-- An admissible endpoint family has a finite net in its rank profiles.
The representative measures are admissible with the same constants. -/
theorem finite_cover_tallRectangleEndpointProfiles
    {L U ε : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) (hε : 0 < ε) :
    ∃ T : Set (ℝ → ℝ), T.Finite ∧
      (∀ G ∈ T, TallRectangleEndpointProfile L U G) ∧
      ∀ H, TallRectangleEndpointProfile L U H →
        ∃ G ∈ T, TallTailApprox ε
          (fun z => (tallRankProfileMeasure H (L^(3/2:ℝ))).real (Ici z))
          (fun z => (tallRankProfileMeasure G (L^(3/2:ℝ))).real (Ici z)) := by
  classical
  let M := L^(3/2:ℝ)
  let R := Icc (0:ℝ) M
  let P := {H : ℝ → ℝ // TallRectangleEndpointProfile L U H}
  letI : CompactSpace R := isCompact_iff_compactSpace.mp isCompact_Icc
  let restrictP (H : P) : R →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun r => H.val r,continuousOn_iff_continuous_restrict.mp H.2.1⟩
  let S : Set (R →ᵇ ℝ) := range restrictP
  have hS : S ⊆ tallRectangleRegularProfiles M (-U*L) U U := by
    rintro f ⟨H,rfl⟩
    refine ⟨fun r => H.2.2.2.1 r r.2,fun r s => ?_⟩
    change dist (H.val r) (H.val s) ≤ U*dist ((r:ℝ)^(2/3:ℝ)) ((s:ℝ)^(2/3:ℝ))
    rw [Real.dist_eq,Real.dist_eq]
    obtain hrs | hsr := le_total (r:ℝ) s
    · have h := H.2.2.2.2.1 r r.2 s s.2 hrs
      rw [abs_of_nonneg (sub_nonneg.mpr (H.2.2.1 r.2 s.2 hrs)),
        abs_sub_comm ((r:ℝ)^(2/3:ℝ)),abs_of_nonneg]
      · exact h
      · exact sub_nonneg.mpr (Real.rpow_le_rpow r.2.1 hrs (by norm_num))
    · have h := H.2.2.2.2.1 s s.2 r r.2 hsr
      rw [abs_sub_comm (H.val r),abs_of_nonneg (sub_nonneg.mpr (H.2.2.1 s.2 r.2 hsr)),
        abs_of_nonneg]
      · exact h
      · exact sub_nonneg.mpr (Real.rpow_le_rpow s.2.1 hsr (by norm_num))
  obtain ⟨D,hDS,hD,hCover⟩ := finite_cover_tallRectangleRegularProfiles hU hS hε
  have hRep (f : D) : ∃ H : P, restrictP H = f.val := hDS f.2
  let rep (f : D) : P := Classical.choose (hRep f)
  let T := range (fun f : D => (rep f).val)
  haveI : Finite D := hD.to_subtype
  refine ⟨T,finite_range _,?_,?_⟩
  · rintro G ⟨f,rfl⟩
    exact (rep f).2
  · intro H hH
    let f := restrictP ⟨H,hH⟩
    obtain ⟨g,hg,hDist⟩ := hCover f (mem_range_self _)
    let G := rep ⟨g,hg⟩
    have hEq : restrictP G = g := Classical.choose_spec (hRep ⟨g,hg⟩)
    have hNear (r : ℝ) (hr : r ∈ Icc 0 M) : |G.val r-H r| ≤ ε := by
      rw [abs_sub_comm]
      have h := hDist (⟨r,hr⟩ : R)
      rw [← hEq] at h
      exact h.le
    refine ⟨G.val,mem_range_self (⟨g,hg⟩ : D),fun z => ?_⟩
    have h := tallRankProfileMeasure_tail_of_supnorm (G := G.val) (H := H)
      (Real.rpow_nonneg hL _) G.2.2.1 hH.2.1 hNear z
    exact ⟨(sub_le_self _ hε.le).trans h.1,h.2.trans (le_add_of_nonneg_right hε.le)⟩

end

end AggarwalHuang
