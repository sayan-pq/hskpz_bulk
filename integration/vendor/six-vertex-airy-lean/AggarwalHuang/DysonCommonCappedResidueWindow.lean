import AggarwalHuang.DysonCappedMixedResidueGeometry
import AggarwalHuang.CompactComplexExteriorLines

/-! # Source-avoiding capped arcs fit inside common moving exterior vertical lines -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

structure DysonCommonCappedResidueWindow {n : ℕ} (x : Fin n → ℝ)
    (S₁ S₂ : ℝ → ℂ) (GA GB : VerticalGraph) (r₁ r₂ T P cL cR : ℝ)
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) : Prop where
  left : cL < -3*P
  right : 3*P < cR
  core₁ : ∀ q ∈ Icc (-r₁) r₁,cL < (S₁ q).re ∧ (S₁ q).re < cR
  core₂ : ∀ q ∈ Icc (-r₂) r₂,cL < (S₂ q).re ∧ (S₂ q).re < cR
  far₁ : ∀ (left : Bool) (q : ℝ),q ∈ Icc (if left then -T-1 else r₁) (if left then -r₁ else T+1) →
    cL < ((C₁.selectArc left).path q).re ∧ ((C₁.selectArc left).path q).re < cR
  far₂ : ∀ (left : Bool) (q : ℝ),q ∈ Icc (if left then -T-1 else r₂) (if left then -r₂ else T+1) →
    cL < ((C₂.selectArc left).path q).re ∧ ((C₂.selectArc left).path q).re < cR
  nodes₁ : ∀ (left : Bool) (q : ℝ),q ∈ Icc (if left then -T-1 else r₁) (if left then -r₁ else T+1) →
    ∀ i,(C₁.selectArc left).path q ≠ (x i:ℂ)
  nodes₂ : ∀ (left : Bool) (q : ℝ),q ∈ Icc (if left then -T-1 else r₂) (if left then -r₂ else T+1) →
    ∀ i,(C₂.selectArc left).path q ≠ (x i:ℂ)

theorem eventually_exists_dyson_common_capped_residue_window {n : ℕ} (x : Fin n → ℝ)
    {S₁ S₂ : ℝ → ℂ} {GA GB : VerticalGraph} {r₁ r₂ P A : ℝ}
    (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hUpper₁ : ∀ q,0 < (S₁ q).im) (hUpper₂ : ∀ q,0 < (S₂ q).im)
    (hSource : ∀ i,|x i| ≤ A)
    (hRight₁ : Tendsto (fun q => (S₁ q).re) atTop atTop)
    (hLeft₁ : Tendsto (fun q => (S₁ q).re) atBot atBot)
    (hRight₂ : Tendsto (fun q => (S₂ q).re) atTop atTop)
    (hLeft₂ : Tendsto (fun q => (S₂ q).re) atBot atBot) :
    ∀ᶠ T in atTop,∀ C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T,
      ∀ C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T,∃ cL cR,
        DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂ := by
  have hNeg₁ := hLeft₁.comp tendsto_neg_atTop_atBot
  have hNeg₂ := hLeft₂.comp tendsto_neg_atTop_atBot
  filter_upwards [hRight₁.eventually_gt_atTop (A+1),hRight₂.eventually_gt_atTop (A+1),
    hNeg₁.eventually_lt_atBot (-A-1),hNeg₂.eventually_lt_atBot (-A-1)] with T hR₁ hR₂ hL₁ hL₂ C₁ C₂
  change (S₁ (-T)).re < -A-1 at hL₁
  change (S₂ (-T)).re < -A-1 at hL₂
  let K₁ := S₁ '' Icc (-r₁) r₁
  let K₂ := S₂ '' Icc (-r₂) r₂
  let L₁ := C₁.leftArc.path '' Icc (-T-1) (-r₁)
  let U₁ := C₁.rightArc.path '' Icc r₁ (T+1)
  let L₂ := C₂.leftArc.path '' Icc (-T-1) (-r₂)
  let U₂ := C₂.rightArc.path '' Icc r₂ (T+1)
  let K := K₁ ∪ K₂ ∪ L₁ ∪ U₁ ∪ L₂ ∪ U₂
  have hK₁ : IsCompact K₁ := isCompact_Icc.image hS₁
  have hK₂ : IsCompact K₂ := isCompact_Icc.image hS₂
  have hL₁C : IsCompact L₁ := isCompact_Icc.image_of_continuousOn C₁.leftArc.continuousOn_path
  have hU₁C : IsCompact U₁ := isCompact_Icc.image_of_continuousOn C₁.rightArc.continuousOn_path
  have hL₂C : IsCompact L₂ := isCompact_Icc.image_of_continuousOn C₂.leftArc.continuousOn_path
  have hU₂C : IsCompact U₂ := isCompact_Icc.image_of_continuousOn C₂.rightArc.continuousOn_path
  have hKC : IsCompact K := ((((hK₁.union hK₂).union hL₁C).union hU₁C).union hL₂C).union hU₂C
  obtain ⟨cL,cR,hcL,hcR,hWindow⟩ := IsCompact.exists_strict_real_exterior_lines hKC (3*P)
  have hNode₁ := C₁.avoid_real_source x hUpper₁ hSource
    (show A < |(S₁ (-T)).re| from by linarith only [hL₁,neg_le_abs (S₁ (-T)).re])
    (show A < |(S₁ T).re| from by linarith only [hR₁,le_abs_self (S₁ T).re])
  have hNode₂ := C₂.avoid_real_source x hUpper₂ hSource
    (show A < |(S₂ (-T)).re| from by linarith only [hL₂,neg_le_abs (S₂ (-T)).re])
    (show A < |(S₂ T).re| from by linarith only [hR₂,le_abs_self (S₂ T).re])
  refine ⟨cL,cR,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · linarith only [hcL,le_abs_self (3*P)]
  · linarith only [hcR,le_abs_self (3*P)]
  · intro q hq
    apply hWindow
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_image_of_mem S₁ hq)))))
  · intro q hq
    apply hWindow
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_image_of_mem S₂ hq)))))
  · intro left q hq
    cases left
    · apply hWindow
      exact Or.inl (Or.inl (Or.inr (mem_image_of_mem C₁.rightArc.path hq)))
    · apply hWindow
      exact Or.inl (Or.inl (Or.inl (Or.inr (mem_image_of_mem C₁.leftArc.path hq))))
  · intro left q hq
    cases left
    · apply hWindow
      exact Or.inr (mem_image_of_mem C₂.rightArc.path hq)
    · apply hWindow
      exact Or.inl (Or.inr (mem_image_of_mem C₂.leftArc.path hq))
  · intro left q hq
    cases left
    · exact hNode₁.2 q hq
    · exact hNode₁.1 q hq
  · intro left q hq
    cases left
    · exact hNode₂.2 q hq
    · exact hNode₂.1 q hq

end
end AggarwalHuang
