module

public import HalfSpaceKPZ.Polymer.AiryEntranceGapRecursion
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Depth interpolation for the Airy directional entrance estimate -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Adding one more starting line increases the minimum jump-cost
drop over a later terminal interval. -/
theorem lineEnsembleLastPassageJumpCost_drop_le_succ
    (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) {s a y : ℝ} (hsa : s ≤ a) (hay : a ≤ y) :
    lineEnsembleLastPassageJumpCost f base k s a-lineEnsembleLastPassageJumpCost f base k s y ≤
      lineEnsembleLastPassageJumpCost f base (k+1) s a-
        lineEnsembleLastPassageJumpCost f base (k+1) s y := by
  obtain ⟨⟨v,hv,hOpt⟩,_⟩ := lineEnsembleLastPassageJumpCost_firstJump f base k hsa
  have hUpper := (lineEnsembleLastPassageJumpCost_firstJump f base k (hsa.trans hay)).2
    v ⟨hv.1,hv.2.trans hay⟩
  have hDrop := lineEnsembleLastPassageJumpCost_drop_mono_source f base k hv.1 hv.2 hay
  linarith only [hOpt,hUpper,hDrop]

/-- The drop is monotone at fixed start when more starting ranks are
available. The argument compares drops, so it does not require rank order. -/
theorem lineEnsembleLastPassageJumpCost_drop_mono_depth
    (f : ℕ → C(ℝ,ℝ)) (base : ℕ) {j k : ℕ} (hjk : j ≤ k)
    {s a y : ℝ} (hsa : s ≤ a) (hay : a ≤ y) :
    lineEnsembleLastPassageJumpCost f base j s a-lineEnsembleLastPassageJumpCost f base j s y ≤
      lineEnsembleLastPassageJumpCost f base k s a-lineEnsembleLastPassageJumpCost f base k s y :=
  monotone_nat_of_le_succ (fun n ↦ lineEnsembleLastPassageJumpCost_drop_le_succ f base n hsa hay) hjk

/-- Changing depth and slope preserves comparison when the shallower
canonical start is to the left of the deeper canonical start. -/
theorem airyEntranceRestoredIncrement_le_of_depth_ratio (f : ℕ → C(ℝ,ℝ))
    {x x' : ℝ} (hx' : 0 < x') (hx : 0 < x) {j k : ℕ} (hjk : j ≤ k)
    (hRatio : ((k+1:ℕ):ℝ)*x' ≤ ((j+1:ℕ):ℝ)*x)
    {a y : ℝ} (ha : airySheetLastPassageStart x k ≤ a) (hay : a ≤ y) :
    airyEntranceRestoredIncrement f x' a y j ≤ airyEntranceRestoredIncrement f x a y k := by
  have hs : airySheetLastPassageStart x' j ≤ airySheetLastPassageStart x k := by
    unfold airySheetLastPassageStart
    apply neg_le_neg
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity : 0 < 2*x) (by positivity : 0 < 2*x')).mpr
    linarith only [hRatio]
  have hSource := lineEnsembleLastPassageJumpCost_drop_mono_source f 0 j hs ha hay
  have hDepth := lineEnsembleLastPassageJumpCost_drop_mono_depth f 0 hjk ha hay
  rw [airyEntranceRestoredIncrement_eq_jumpCost_drop,airyEntranceRestoredIncrement_eq_jumpCost_drop]
  exact add_le_add le_rfl (hSource.trans hDepth)

/-- A lower-growth estimate along dyadic widths at half the target
direction suffices for all large depths in the target direction. -/
theorem airyEntrance_directional_growth_of_dyadic_depths
    {x : ℝ} (hx : 0 < x) (y : ℝ)
    (hDyadic : ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < y, ∀ᶠ m : ℕ in atTop,
      parabolicAiryRankedPathLaw
        {f | airyEntranceRestoredIncrement f (x/2) a y (2^m-1) ≤ M} ≤ ε) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < y, ∀ᶠ k : ℕ in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a y k ≤ M} ≤ ε := by
  intro M ε hε
  obtain ⟨a,ha,hTail⟩ := hDyadic M ε hε
  refine ⟨a,ha,?_⟩
  let q (k : ℕ) := Nat.log 2 (k+1)
  have hq : Tendsto q atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2^m)] with k hk
    change m ≤ Nat.log 2 (k+1)
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (hk.trans (Nat.le_succ _))
  filter_upwards [hq.eventually hTail,
    (tendsto_airySheetLastPassageStart_atBot hx).eventually_le_atBot a] with k hk haK
  have hlo : 2^(q k) ≤ k+1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : k+1 < 2*2^(q k) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)
    simpa only [q,pow_succ,mul_comm] using h
  have hp : 0 < 2^(q k) := pow_pos (by decide : 0 < (2:ℕ)) _
  have hj : 2^(q k)-1 ≤ k := by omega
  have hRatio : ((k+1:ℕ):ℝ)*(x/2) ≤ (((2^(q k)-1+1:ℕ):ℝ))*x := by
    rw [Nat.sub_add_cancel hp]
    have h : ((k+1:ℕ):ℝ) ≤ 2*((2^(q k):ℕ):ℝ) := by exact_mod_cast hhi.le
    have hh := mul_le_mul_of_nonneg_right h (half_pos hx).le
    linarith only [hh]
  refine (measure_mono ?_).trans hk
  intro f hf
  exact (airyEntranceRestoredIncrement_le_of_depth_ratio f (half_pos hx) hx hj hRatio haK ha.le).trans hf

/-- Freeze the restored ranked heights at time zero. This retains all
single-time ranked laws but removes the fluctuations in each rank. -/
def frozenParabolicAiryRankedPath (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  ⟨fun t ↦ f i 0-t^2,continuous_const.sub (continuous_id.pow 2)⟩

theorem measurable_frozenParabolicAiryRankedPath : Measurable frozenParabolicAiryRankedPath := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval (0:ℝ)).comp (measurable_pi_apply i)).sub_const _

/-- Under the frozen law, every restored single-time ranked configuration
has its exact actual Airy law, including joint gaps at every rank. -/
theorem map_frozenParabolicAiryRankedPath_restored_single_time (t : ℝ) :
    (parabolicAiryRankedPathLaw.map frozenParabolicAiryRankedPath).map
        (fun f : ℕ → C(ℝ,ℝ) ↦ fun i : ℕ ↦ f i t+t^2) =
      parabolicAiryRankedPathLaw.map (fun f : ℕ → C(ℝ,ℝ) ↦ fun i : ℕ ↦ f i t+t^2) := by
  let E (t : ℝ) (f : ℕ → C(ℝ,ℝ)) (i : ℕ) := f i t+t^2
  have mE (t : ℝ) : Measurable (E t) := Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).add_const _
  have hFreeze : E t ∘ frozenParabolicAiryRankedPath = E 0 := by
    funext f i
    simp only [Function.comp_apply,E,frozenParabolicAiryRankedPath,ContinuousMap.coe_mk,
      sub_add_cancel,zero_pow (by decide : 2 ≠ 0),add_zero]
  let T := parabolicAiryRankedPathTranslate t
  have hTranslate : E 0 ∘ T = E t := by
    funext f i
    simp [E,T,parabolicAiryRankedPathTranslate_apply]
  change (parabolicAiryRankedPathLaw.map frozenParabolicAiryRankedPath).map (E t) =
    parabolicAiryRankedPathLaw.map (E t)
  rw [Measure.map_map (mE t) measurable_frozenParabolicAiryRankedPath,hFreeze,
    ← hTranslate,← Measure.map_map (mE 0) (continuous_parabolicAiryRankedPathTranslate t).measurable,
    map_parabolicAiryRankedPathLaw_translate]

theorem parabolicAiryRankedPathTranslate_frozen (t : ℝ) (f : ℕ → C(ℝ,ℝ)) :
    parabolicAiryRankedPathTranslate t (frozenParabolicAiryRankedPath f) =
      frozenParabolicAiryRankedPath f := by
  funext i
  ext u
  simp only [parabolicAiryRankedPathTranslate_apply,frozenParabolicAiryRankedPath,ContinuousMap.coe_mk]
  ring

/-- The restored increments of the frozen ensemble vanish even though
its single-time ranked distributions are exactly the Airy distributions. -/
theorem airyEntranceRestoredIncrement_frozen (f : ℕ → C(ℝ,ℝ))
    {x a y : ℝ} (k : ℕ) (ha : airySheetLastPassageStart x k ≤ a)
    (hy : airySheetLastPassageStart x k ≤ y) :
    airyEntranceRestoredIncrement (frozenParabolicAiryRankedPath f) x a y k = 0 := by
  let g : C(ℝ,ℝ) := ⟨fun t ↦ -t^2,(continuous_id.pow 2).neg⟩
  let c (i : ℕ) := f i 0
  have he : frozenParabolicAiryRankedPath f = fun i ↦ g+ContinuousMap.const ℝ (c i) := by
    funext i
    ext t
    simp only [frozenParabolicAiryRankedPath,g,c,ContinuousMap.coe_mk,add_apply,
      ContinuousMap.const_apply]
    ring
  rw [airyEntranceRestoredIncrement,airySheetLastPassageIncrement,he,
    lineEnsembleLastPassage_eq_of_common_profile g c 0 k hy,
    lineEnsembleLastPassage_eq_of_common_profile g c 0 k ha]
  dsimp only [g,ContinuousMap.coe_mk]
  ring

end HalfSpaceKPZ.Polymer
