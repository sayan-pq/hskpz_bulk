module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEarlyBranch
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFiniteTodaLaw
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteKernelInduction

/-! # Finite-start rank-three Toda paths and causal restart -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem oyRankTwoFinitePathFromRows_clamp (z : (Fin 2 → ℝ) × (Fin 1 → ℝ))
    (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) :
    oyGiventalClampFuture (oyRankTwoFinitePathFromRows z p) = oyRankTwoFinitePathFromRows z p := by
  funext i
  apply ContinuousMap.ext
  intro s
  by_cases hs : 0 ≤ s
  · exact oyGiventalClampFuture_of_nonneg _ _ hs
  · have h := le_of_not_ge hs
    have he : (max 0 s).toNNReal = s.toNNReal := by
      rw [max_eq_left h,Real.toNNReal_of_nonpos h,Real.toNNReal_zero]
    change oyRankTwoFinitePathFromRows z p i (max 0 s) = oyRankTwoFinitePathFromRows z p i s
    simp only [oyRankTwoFinitePathFromRows,oyRankTwoFinitePaths,ContinuousMap.coe_mk,he]

theorem map_oyRankTwoFinitePathKernel_clampFuture :
    oyRankTwoFinitePathKernel.map oyGiventalClampFuture = oyRankTwoFinitePathKernel := by
  ext x A mA
  rw [Kernel.map_apply _ (measurable_oyGiventalClampFuture 1),oyRankTwoFinitePathKernel_apply]
  let F := fun p : (Fin 1 → ℝ) × (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) ↦
    oyRankTwoFinitePathFromRows (x,p.1) p.2
  have mF : Measurable F := measurable_oyRankTwoFinitePathFromRows.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [Measure.map_map (measurable_oyGiventalClampFuture 1) mF]
  have hF : oyGiventalClampFuture ∘ F = F := funext fun p ↦ oyRankTwoFinitePathFromRows_clamp (x,p.1) p.2
  rw [hF]

/-- Finite-path Toda transition used for a three-line lower row.
The continuous path is held at its initial value before time zero. -/
@[expose] def oyRankThreeFinitePathKernel : Kernel (Fin (2+1) → ℝ) (Fin (2+1) → C(ℝ,ℝ)) :=
  (oyGiventalFiniteUpperKernel 1 oyRankTwoFinitePathKernel).map oyGiventalClampFuture

instance isMarkovKernel_oyRankThreeFinitePathKernel : IsMarkovKernel oyRankThreeFinitePathKernel := by
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  let _ := isMarkovKernel_oyGiventalFiniteUpperKernel 1 oyRankTwoFinitePathKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_oyGiventalClampFuture 2)

theorem oyRankThreeFiniteStartTodaLaw : OYFiniteStartTodaLaw 2 oyRankThreeFinitePathKernel := by
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  exact (oyFiniteStartTodaLaw_succ_of_mixedStep oyRankTwoFiniteStartTodaLaw
    map_oyRankTwoFinitePathKernel_clampFuture oyGiventalMixedStepLaw_rankThree).clampFuture

theorem map_oyRankThreeFinitePathKernel_clampFuture :
    oyRankThreeFinitePathKernel.map oyGiventalClampFuture = oyRankThreeFinitePathKernel := by
  let F := oyGiventalClampFuture (n := 2)
  have hF : F ∘ F = F := by
    funext p i
    apply ContinuousMap.ext
    intro t
    change p i (max 0 (max 0 t)) = p i (max 0 t)
    rw [max_eq_right (le_max_left _ _)]
  unfold oyRankThreeFinitePathKernel
  rw [← Kernel.map_comp_right _ (measurable_oyGiventalClampFuture 2) (measurable_oyGiventalClampFuture 2)]
  change (_ : Kernel (Fin 3 → ℝ) (Fin 3 → C(ℝ,ℝ))).map (F ∘ F) = _
  rw [hF]

/-- The three-line trajectory has the exact finite-start restart law
required to insert an independent fourth Brownian line. -/
theorem actualOYLowerPathRestart_rankThree : ActualOYLowerPathRestart 2 oyRankThreeFinitePathKernel := by
  let _ := isMarkovKernel_oyRankThreeFinitePathKernel
  have h : ActualOYLowerPathRestart 2 (oyRankThreeFinitePathKernel.map oyGiventalClampFuture) :=
    actualOYLowerPathRestart_of_whittaker actualOYWhittakerTodaLaw_rankThree
      oyRankThreeFinitePathKernel oyRankThreeFiniteStartTodaLaw
  rwa [map_oyRankThreeFinitePathKernel_clampFuture] at h

theorem actualOYGiventalGridRestartAtRank_rankFour :
    ActualOYGiventalGridRestartAtRank 2 oyRankThreeFinitePathKernel := by
  let _ := isMarkovKernel_oyRankThreeFinitePathKernel
  exact actualOYGiventalGridRestartAtRank_of_lowerPathRestart actualOYLowerPathRestart_rankThree

end HalfSpaceKPZ.Polymer
