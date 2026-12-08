import AggarwalHuang.DysonNativeEnclosingTransfer

/-!
# An enclosing contour assembled from a left cap, an upper core, and a right cap
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 900000

theorem DysonContourArc.concatenate_image_subset {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (L : DysonContourArc a c) (R : DysonContourArc c b) (hJoin : L.path c=R.path c)
    (hRightStart : HasDerivWithinAt R.path (R.velocity c) (Ioi c) c) :
    (L.concatenate hac hcb R hJoin hRightStart).path '' Icc a b ⊆
      L.path '' Icc a c ∪ R.path '' Icc c b := by
  rintro _ ⟨q,hq,rfl⟩
  by_cases hqc : q ≤ c
  · left
    exact ⟨q,⟨hq.1,hqc⟩,(L.concatenate_path_left hac hcb R hJoin hRightStart hqc).symm⟩
  · right
    exact ⟨q,⟨le_of_not_ge hqc,hq.2⟩,
      (L.concatenate_path_right hac hcb R hJoin hRightStart (le_of_not_ge hqc)).symm⟩

theorem exists_dyson_enclosing_from_three_native_arcs {a c d b : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (L : DysonContourArc a c) (M : DysonContourArc c d) (R : DysonContourArc d b)
    (hLM : L.path c=M.path c) (hMR : M.path d=R.path d)
    (hMStart : HasDerivWithinAt M.path (M.velocity c) (Ioi c) c)
    (hRStart : HasDerivWithinAt R.path (R.velocity d) (Ioi d) d)
    (hStart : L.path a=(a:ℂ)) (hEnd : R.path b=(b:ℂ))
    (hLUpper : ∀ q ∈ Ioc a c,0 < (L.path q).im)
    (hMUpper : ∀ q ∈ Icc c d,0 < (M.path q).im)
    (hRUpper : ∀ q ∈ Ico d b,0 < (R.path q).im)
    (hLRight : ∀ q ∈ Icc a c,(L.path q).re ≤ b)
    (hMRight : ∀ q ∈ Icc c d,(M.path q).re ≤ b)
    (hRRight : ∀ q ∈ Icc d b,(R.path q).re ≤ b) :
    ∃ Γ : DysonEnclosingContour a b,
      Γ.lower=Γ.upper.conjugate ∧
      (∀ q ∈ Icc a c,Γ.upper.path q=L.path q) ∧
      (∀ q ∈ Icc c d,Γ.upper.path q=M.path q) ∧
      (∀ q ∈ Icc d b,Γ.upper.path q=R.path q) ∧
      ∀ f : ℂ → ℂ,ContinuousOn f (L.path '' Icc a c ∪ M.path '' Icc c d ∪ R.path '' Icc d b) →
        Γ.upper.integral f=L.integral f+M.integral f+R.integral f := by
  let J := L.concatenate hac hcd M hLM hMStart
  have hJd : J.path d=R.path d :=
    (L.concatenate_path_right hac hcd M hLM hMStart hcd).trans hMR
  let U := J.concatenate (hac.trans hcd) hdb R hJd hRStart
  have hFirst (q : ℝ) (hq : q ≤ c) : U.path q=L.path q :=
    (J.concatenate_path_left (hac.trans hcd) hdb R hJd hRStart (hq.trans hcd)).trans
      (L.concatenate_path_left hac hcd M hLM hMStart hq)
  have hMiddle (q : ℝ) (hq : q ∈ Icc c d) : U.path q=M.path q :=
    (J.concatenate_path_left (hac.trans hcd) hdb R hJd hRStart hq.2).trans
      (L.concatenate_path_right hac hcd M hLM hMStart hq.1)
  have hLast (q : ℝ) (hq : d ≤ q) : U.path q=R.path q :=
    J.concatenate_path_right (hac.trans hcd) hdb R hJd hRStart hq
  have hUStart : U.path a=(a:ℂ) := (hFirst a hac).trans hStart
  have hUEnd : U.path b=(b:ℂ) := (hLast b hdb).trans hEnd
  have hUUpper (q : ℝ) (hq : q ∈ Ioo a b) : 0 < (U.path q).im := by
    by_cases hqc : q ≤ c
    · rw [hFirst q hqc]
      exact hLUpper q ⟨hq.1,hqc⟩
    · by_cases hqd : q ≤ d
      · rw [hMiddle q ⟨le_of_not_ge hqc,hqd⟩]
        exact hMUpper q ⟨le_of_not_ge hqc,hqd⟩
      · rw [hLast q (le_of_not_ge hqd)]
        exact hRUpper q ⟨le_of_not_ge hqd,hq.2⟩
  have hURight (q : ℝ) (hq : q ∈ Icc a b) : (U.path q).re ≤ b := by
    by_cases hqc : q ≤ c
    · rw [hFirst q hqc]
      exact hLRight q ⟨hq.1,hqc⟩
    · by_cases hqd : q ≤ d
      · rw [hMiddle q ⟨le_of_not_ge hqc,hqd⟩]
        exact hMRight q ⟨le_of_not_ge hqc,hqd⟩
      · rw [hLast q (le_of_not_ge hqd)]
        exact hRRight q ⟨le_of_not_ge hqd,hq.2⟩
  let Γ := dysonNativeEnclosingContourOfUpper U hUStart hUEnd hUUpper hURight
  refine ⟨Γ,rfl,fun q hq => hFirst q hq.2,hMiddle,fun q hq => hLast q hq.1,?_⟩
  intro f hf
  have hImage := L.concatenate_image_subset hac hcd M hLM hMStart
  have hFJ : ContinuousOn f (J.path '' Icc a d ∪ R.path '' Icc d b) := by
    apply hf.mono
    intro z hz
    rcases hz with hz|hz
    · exact Or.inl (hImage hz)
    · exact Or.inr hz
  have hFLM : ContinuousOn f (L.path '' Icc a c ∪ M.path '' Icc c d) :=
    hf.mono subset_union_left
  change U.integral f=_
  rw [J.integral_concatenate (hac.trans hcd) hdb R hJd hRStart hFJ,
    L.integral_concatenate hac hcd M hLM hMStart hFLM]

end

end AggarwalHuang
