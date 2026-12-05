module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceRestartCoupling
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceBranchContinuity
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTriangleRecursiveDynamics
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoGiventalTodaLaw
public import HalfSpaceKPZ.Polymer.OConnellYorRankOneTodaBridge
import HalfSpaceKPZ.Probability.ResamplingLawLimit
import HalfSpaceKPZ.Probability.WeakConvergenceCoupling

/-! # The exact actual narrow-wedge branching and Toda bridges at all widths -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The actual adjacent row at any positive time has the Whittaker
branching law once the exact causal restart of the lower row is known. -/
theorem oyActualEntranceRowsLaw_branch_of_restart {n : ℕ}
    (hR : ActualOYGiventalGridRestartAtRank n (oyGiventalTriangleRestartKernel n))
    {u : ℝ} (hu : 0 < u) :
    oyActualEntranceRowsLaw n u = (oyActualEntranceRowsLaw n u).fst.compProd (oyGiventalRankHiddenKernel n) := by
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
  let ρ (j : ℕ) := oyEntranceRestartCoupling n (s j) (T j)
  let ν (j : ℕ) := (ρ j).snd.toProbabilityMeasure
  let μ := (oyActualEntranceRowsLaw n u).toProbabilityMeasure
  have hν : Tendsto ν atTop (𝓝 μ) := by
    refine tendsto_probabilityMeasure_of_close_couplings (ρ := ρ)
      (fun j ↦ oyEntranceRestartCoupling_fst hR (hs j) (hsu j)) (fun _ ↦ rfl) ?_
    exact fun _ hε ↦ (tendsto_oyEntranceRestartCoupling_close n u hε).comp hs₀
  let B := oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  have hB : Continuous (fun p : OYGiventalRows n ↦ (B p.1).toProbabilityMeasure) :=
    (continuous_oyGiventalRankHidden_probability n).comp continuous_fst
  have hId : (fun p : OYGiventalRows n ↦ (p.1,p.2)) = id := by funext p; cases p; rfl
  have hνBranch (j : ℕ) : (ν j : Measure (OYGiventalRows n)).map
      (fun p ↦ (p.1,p.2)) = ((ν j : Measure (OYGiventalRows n)).map Prod.fst).compProd B := by
    rw [hId,Measure.map_id]
    exact oyEntranceRestartCoupling_snd_branch n (s j) (hT j)
  have hLimit := map_eq_compProd_of_ae_varying_kernel hν
    (A := Prod.fst) (I := Prod.snd) continuous_fst continuous_snd (fun _ ↦ B) B
    (ae_of_all _ fun x ↦ (hB.continuousAt (x := x)).tendsto.comp tendsto_snd)
    (Eventually.of_forall hνBranch)
  rw [hId,Measure.map_id] at hLimit
  exact hLimit

theorem actualOYGiventalEarlyBranchAtRank_of_restart {n : ℕ}
    (hR : ActualOYGiventalGridRestartAtRank n (oyGiventalTriangleRestartKernel n)) :
    ActualOYGiventalEarlyBranchAtRank n := by
  intro a ha
  let s : Ioo (0:ℝ) a := ⟨a/2,half_pos ha,half_lt_self ha⟩
  refine ⟨s,?_⟩
  have h := oyActualEntranceRowsLaw_branch_of_restart hR s.property.1
  have hReads : oyActualEntranceRows n s.val =
      fun ω ↦ (oyGiventalObservedUpper n s.val ω,oyGiventalObservedLower n s.val ω) :=
    funext (oyActualEntranceRows_of_pos n s.property.1)
  rw [oyActualEntranceRowsLaw,hReads,Measure.fst,Measure.map_map measurable_fst
    ((measurable_oyGiventalObservedUpper n s.property.1).prodMk
      (measurable_oyGiventalObservedLower n s.property.1))] at h
  exact h

/-- An exact lower Toda law yields the causal restart used for the
next upper width. -/
theorem actualOYGiventalGridRestartAtRank_of_whittaker {n : ℕ} (h : ActualOYWhittakerTodaLawAt n) :
    ActualOYGiventalGridRestartAtRank n (oyGiventalTriangleRestartKernel n) := by
  have hP : ActualOYLowerPathRestart n ((oyGiventalTriangleRestartKernel n).map oyGiventalClampFuture) :=
    actualOYLowerPathRestart_of_whittaker h (oyGiventalTriangleRestartKernel n)
      (oyGiventalTriangleRestartKernel_finiteStartTodaLaw n)
  rw [map_oyGiventalTriangleRestartKernel_clampFuture] at hP
  exact actualOYGiventalGridRestartAtRank_of_lowerPathRestart hP

/-- The actual Brownian polymer ranked path is the Whittaker Toda
Doob law at every width of at least two. -/
theorem actualOYWhittakerTodaLaw_succ (n : ℕ) : ActualOYWhittakerTodaLawAt (n+1) := by
  induction n with
  | zero => exact actualOYWhittakerTodaLaw_rankTwo
  | succ n ih =>
      have hR := actualOYGiventalGridRestartAtRank_of_whittaker ih
      exact actualOYWhittakerTodaLawAt_succ_of_earlyBranch (oyGiventalTriangleRestartKernel_mixedStepLaw (n+1))
        hR (actualOYGiventalEarlyBranchAtRank_of_restart hR)

/-- Actual narrow-wedge O'Connell–Yor ensembles have the exact pinned
Toda line law at every finite width. -/
theorem actualOYRankedTodaBridgeLaw_allRanks (n : ℕ) : ActualOYRankedTodaBridgeLawAt n := by
  cases n with
  | zero => exact actualOYRankedTodaBridgeLaw_rankOne
  | succ n => exact actualOYRankedTodaBridgeLaw_at_of_hTransform _ (actualOYWhittakerTodaLaw_succ n).to_hTransform

/-- All-width pinned Toda input of the exact ranked soft Gibbs law. -/
theorem actualOYRankedTodaBridgeLaw_proved : ActualOYRankedTodaBridgeLaw :=
  actualOYRankedTodaBridgeLaw_allRanks

theorem actualOYRankedTodaHTransformLaw_proved : ActualOYRankedTodaHTransformLaw := by
  intro n
  cases n with
  | zero => exact actualOYRankedTodaHTransform_rankOne
  | succ n => exact (actualOYWhittakerTodaLaw_succ n).to_hTransform

end HalfSpaceKPZ.Polymer
