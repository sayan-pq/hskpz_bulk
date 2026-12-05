module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEntrancePassage
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeBranchContinuity
public import HalfSpaceKPZ.Polymer.OConnellYorRankThreeGiventalTodaLaw
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFullHistory
import HalfSpaceKPZ.Probability.ResamplingLawLimit
import HalfSpaceKPZ.Probability.WeakConvergenceCoupling

/-! # Narrow-wedge branching for width three from the local mixed law -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

local instance : IsMarkovKernel (oyGiventalRankHiddenKernel 1) := isMarkovKernel_oyGiventalRankHiddenKernel 1

/-- Width-three single-time branching follows from the width-three
finite-start mixed semigroup. The singular narrow-wedge entrance is
obtained by a same-noise coupling with normalized Whittaker triangles. -/
theorem oyRankThreeActualRowsLaw_branch_of_mixedStep
    (hM : OYGiventalMixedStepLaw 1 oyRankTwoFinitePathKernel) {u : ℝ} (hu : 0 < u) :
    oyRankThreeActualRowsLaw u = (oyRankThreeActualRowsLaw u).fst.compProd (oyGiventalRankHiddenKernel 1) := by
  let s (j : ℕ) : ℝ := u / ((j:ℝ)+2)
  have hs (j : ℕ) : 0 < s j := by dsimp [s]; positivity
  have hsu (j : ℕ) : s j < u := by
    dsimp [s]
    exact div_lt_self hu (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hs₀ : Tendsto s atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall hs⟩
    have h := (tendsto_const_div_atTop_nhds_zero_nat u).comp (tendsto_add_atTop_nat 2)
    change Tendsto (fun j : ℕ ↦ u / ((↑(j+2)):ℝ)) atTop (𝓝 0) at h
    simpa only [s,Nat.cast_add,Nat.cast_ofNat] using h
  let T (j : ℕ) : ℝ≥0 := (u-s j).toNNReal
  have hT (j : ℕ) : 0 < T j := Real.toNNReal_pos.mpr (sub_pos.mpr (hsu j))
  let ρ (j : ℕ) := oyRankThreeRestartCoupling (s j) (T j)
  let ν (j : ℕ) := (ρ j).snd.toProbabilityMeasure
  let μ := (oyRankThreeActualRowsLaw u).toProbabilityMeasure
  have hν : Tendsto ν atTop (𝓝 μ) := by
    refine tendsto_probabilityMeasure_of_close_couplings (ρ := ρ)
      (fun j ↦ oyRankThreeRestartCoupling_fst (hs j) (hsu j)) (fun _ ↦ rfl) ?_
    exact fun _ hε ↦ (tendsto_oyRankThreeRestartCoupling_close u hε).comp hs₀
  let B := oyGiventalRankHiddenKernel 1
  have hB : Continuous (fun p : OYGiventalRows 1 ↦ (B p.1).toProbabilityMeasure) :=
    continuous_oyGiventalRankThreeHidden_probability.comp continuous_fst
  have hId : (fun p : OYGiventalRows 1 ↦ (p.1,p.2)) = id := by funext p; cases p; rfl
  have hνBranch (j : ℕ) : (ν j : Measure (OYGiventalRows 1)).map
      (fun p ↦ (p.1,p.2)) = ((ν j : Measure (OYGiventalRows 1)).map Prod.fst).compProd B := by
    rw [hId,Measure.map_id]
    exact oyRankThreeRestartCoupling_snd_branch hM (s j) (hT j)
  have hLimit := map_eq_compProd_of_ae_varying_kernel hν
    (A := Prod.fst) (I := Prod.snd) continuous_fst continuous_snd (fun _ ↦ B) B
    (ae_of_all _ fun x ↦ (hB.continuousAt (x := x)).tendsto.comp tendsto_snd)
    (Eventually.of_forall hνBranch)
  rw [hId,Measure.map_id] at hLimit
  exact hLimit

/-- The exact early branching premise for the rank-three induction
requires only the checked rank-two lower restart and the local mixed step. -/
theorem actualOYGiventalEarlyBranchAtRank_one_of_mixedStep
    (hM : OYGiventalMixedStepLaw 1 oyRankTwoFinitePathKernel) : ActualOYGiventalEarlyBranchAtRank 1 := by
  intro a ha
  let s : Ioo (0:ℝ) a := ⟨a/2,half_pos ha,half_lt_self ha⟩
  refine ⟨s,?_⟩
  have h := oyRankThreeActualRowsLaw_branch_of_mixedStep hM s.property.1
  have hReads : oyRankThreeActualInitialRows s.val =
      fun ω ↦ (oyGiventalObservedUpper 1 s.val ω,oyGiventalObservedLower 1 s.val ω) :=
    funext (oyRankThreeActualInitialRows_of_pos s.property.1)
  rw [oyRankThreeActualRowsLaw, hReads, Measure.fst, Measure.map_map measurable_fst
    ((measurable_oyGiventalObservedUpper 1 s.property.1).prodMk
      (measurable_oyGiventalObservedLower 1 s.property.1))] at h
  exact h

/-- The actual width-three O'Connell–Yor rows branch at arbitrarily
small positive observation times. -/
theorem actualOYGiventalEarlyBranchAtRank_rankThree : ActualOYGiventalEarlyBranchAtRank 1 :=
  actualOYGiventalEarlyBranchAtRank_one_of_mixedStep oyGiventalMixedStepLaw_rankThree

theorem actualOYWhittakerTodaLaw_rankThree : ActualOYWhittakerTodaLawAt 2 :=
  actualOYWhittakerTodaLaw_rankThree_of_earlyBranch actualOYGiventalEarlyBranchAtRank_rankThree

theorem actualOYRankedTodaBridgeLaw_rankThree : ActualOYRankedTodaBridgeLawAt 2 :=
  actualOYRankedTodaBridgeLaw_rankThree_of_earlyBranch actualOYGiventalEarlyBranchAtRank_rankThree

theorem actualOYRankedGiventalFilter_rankThree : ActualOYRankedGiventalFilterAtRank 1 := by
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  exact actualOYRankedGiventalFilterAtRank_of_early oyGiventalMixedStepLaw_rankThree
    actualOYGiventalGridRestartAtRank_rankThree actualOYGiventalEarlyBranchAtRank_rankThree

end HalfSpaceKPZ.Polymer
