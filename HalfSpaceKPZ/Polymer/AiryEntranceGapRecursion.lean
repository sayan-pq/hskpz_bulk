module

public import HalfSpaceKPZ.Polymer.AiryEntranceJumpCost
public import HalfSpaceKPZ.Polymer.AiryHighRankWindowConcentration

/-! # A variational recurrence for the directional entrance cost -/

noncomputable section
public section

open Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The first jump charges exactly the gap between the two lowest
active lines. The remaining term is the same minimization above it. -/
theorem lineEnsembleLastPassageJumpCost_firstJump (f : ℕ → C(ℝ,ℝ)) (base n : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    let D (v : ℝ) := f (base+n) v-f (base+(n+1)) v +
      lineEnsembleLastPassageJumpCost f base n v t
    (∃ v ∈ Icc s t, lineEnsembleLastPassageJumpCost f base (n+1) s t = D v) ∧
      ∀ v ∈ Icc s t, lineEnsembleLastPassageJumpCost f base (n+1) s t ≤ D v := by
  intro D
  obtain ⟨hAttain,hLe⟩ := lineEnsembleLastPassage_lineCut f base n 0 hst
  constructor
  · obtain ⟨v,hv,hV⟩ := hAttain
    rw [Nat.add_zero,lineEnsembleLastPassage_zero f _ hv.1] at hV
    refine ⟨v,hv,?_⟩
    dsimp only [D,lineEnsembleLastPassageJumpCost]
    linarith only [hV]
  · intro v hv
    have h := hLe v hv
    rw [Nat.add_zero,lineEnsembleLastPassage_zero f _ hv.1] at h
    dsimp only [D,lineEnsembleLastPassageJumpCost]
    linarith only [h]

/-- The minimum jump-cost drop for a fixed terminal window increases
as its starting time moves closer to that window. -/
theorem lineEnsembleLastPassageJumpCost_drop_mono_source (f : ℕ → C(ℝ,ℝ)) (base n : ℕ)
    {s s' a y : ℝ} (hs : s ≤ s') (hsa : s' ≤ a) (hay : a ≤ y) :
    lineEnsembleLastPassageJumpCost f base n s a-lineEnsembleLastPassageJumpCost f base n s y ≤
      lineEnsembleLastPassageJumpCost f base n s' a-lineEnsembleLastPassageJumpCost f base n s' y := by
  have h := lineEnsembleLastPassage_add_le_ordered f base n hs hsa hay
  unfold lineEnsembleLastPassageJumpCost
  linarith only [h]

/-- For translated copies of the same profile, no choice of jump times
improves on the single chronological increment. -/
theorem lineEnsembleLastPassage_eq_of_common_profile (g : C(ℝ,ℝ)) (c : ℕ → ℝ)
    (base n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage (fun i ↦ g + ContinuousMap.const ℝ (c i)) base n s t = g t-g s := by
  let f (i : ℕ) := g + ContinuousMap.const ℝ (c i)
  change lineEnsembleLastPassage f base n s t = _
  induction n generalizing s t with
  | zero =>
      rw [lineEnsembleLastPassage_zero f base hst]
      change g t+c base-(g s+c base) = _
      ring
  | succ n ih =>
      obtain ⟨⟨v,hv,hVal⟩,_⟩ := lineEnsembleLastPassage_lineCut f base n 0 hst
      rw [Nat.add_zero,lineEnsembleLastPassage_zero f _ hv.1,ih hv.2] at hVal
      rw [hVal]
      change g v+c (base+(n+1))-(g s+c (base+(n+1)))+(g t-g v) = _
      ring

/-- Exact classical rank locations and parabolic translation symmetry
alone do not impose directional growth. This ensemble has both
properties but its restored last-passage increments vanish. -/
theorem exists_rigid_stationary_ensemble_with_zero_directional_increment :
    ∃ f : ℕ → C(ℝ,ℝ),
      (∀ a : ℝ, StrictAnti fun k ↦ f k a) ∧
      (∀ (k : ℕ) (a : ℝ), f k a+a^2 =
        -airyClassicalRankConstant*((k+1:ℕ):ℝ)^(2/3:ℝ)) ∧
      (∀ a : ℝ, parabolicAiryRankedPathTranslate a f = f) ∧
      ∀ (x a y : ℝ) (n : ℕ), airySheetLastPassageStart x n ≤ a →
        airySheetLastPassageStart x n ≤ y → airyEntranceRestoredIncrement f x a y n = 0 := by
  let g : C(ℝ,ℝ) := ⟨fun a ↦ -a^2, (continuous_id.pow 2).neg⟩
  let c (k : ℕ) := -airyClassicalRankConstant*((k+1:ℕ):ℝ)^(2/3:ℝ)
  let f (k : ℕ) := g + ContinuousMap.const ℝ (c k)
  have hF (k : ℕ) (a : ℝ) : f k a = -a^2+c k := rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · intro a i j hij
    have hN : (((i+1:ℕ):ℝ)) < ((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
    have hP := Real.rpow_lt_rpow (by positivity : 0 ≤ ((i+1:ℕ):ℝ)) hN
      (show (0:ℝ) < 2/3 by norm_num)
    have hC : c j < c i :=
      mul_lt_mul_of_neg_left hP (neg_lt_zero.mpr airyClassicalRankConstant_pos)
    change f j a < f i a
    rw [hF,hF]
    linarith only [hC]
  · intro k a
    rw [hF]
    change -a^2+c k+a^2 = c k
    ring
  · intro a
    funext k
    ext t
    rw [parabolicAiryRankedPathTranslate_apply,hF,hF]
    ring
  · intro x a y n ha hy
    rw [airyEntranceRestoredIncrement,airySheetLastPassageIncrement,
      lineEnsembleLastPassage_eq_of_common_profile g c 0 n hy,
      lineEnsembleLastPassage_eq_of_common_profile g c 0 n ha]
    change (-y^2-(-(airySheetLastPassageStart x n)^2))-(-a^2-(-(airySheetLastPassageStart x n)^2))+y^2-a^2 = 0
    ring

end HalfSpaceKPZ.Polymer
