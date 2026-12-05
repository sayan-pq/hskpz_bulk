module

public import HalfSpaceKPZ.Polymer.AiryBridgeActiveRankTail
public import HalfSpaceKPZ.Polymer.AiryLastPassageShape
import Mathlib.Analysis.PSeries

/-! # The active-rank estimate at the scales of DOV Theorem 6.3 -/

noncomputable section
public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Rank-window width at the balancing scale in DOV 6.3. -/
@[expose] def dov63RankWidth (k : ℕ) : ℕ := ⌊((k+1:ℕ):ℝ)^(1/7:ℝ)⌋₊+1

/-- Number of rank blocks for the first `k+1` lines. -/
@[expose] def dov63RankBlocks (k : ℕ) : ℕ := k/dov63RankWidth k+1

/-- Blocks numbered in the order of the descending last-passage path. -/
@[expose] def dov63RankBlock (k : ℕ) (j : Fin (k+1)) : Fin (dov63RankBlocks k) :=
  ⟨j.val/dov63RankWidth k, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ j.isLt))⟩

theorem dov63RankBlock_mono (k : ℕ) : Monotone (dov63RankBlock k) :=
  fun _ _ h ↦ Nat.div_le_div_right h

/-- Rank of a path step, in the full graph of twice as many lines. -/
@[expose] def dov63PathRank (k : ℕ) (j : Fin (k+1)) : Fin (2*k+2) :=
  ⟨k-j.val,by omega⟩

/-- The upper rank index of the window used to bound one box. -/
@[expose] def dov63BoxUpper (k : ℕ) (a : Fin (dov63RankBlocks k)) : Fin (2*k+2) :=
  ⟨max (dov63RankWidth k-1) (k-a.val*dov63RankWidth k),by
    have hW : dov63RankWidth k-1 ≤ k+1 := by
      simp only [dov63RankWidth,Nat.add_sub_cancel]
      apply Nat.floor_le_of_le
      exact rpow_le_self_of_one_le (Nat.one_le_cast.mpr (Nat.succ_pos k)) (by norm_num)
    omega⟩

/-- The lower rank index of the window used to bound one box. -/
@[expose] def dov63BoxLower (k : ℕ) (a : Fin (dov63RankBlocks k)) : Fin (2*k+2) :=
  ⟨(dov63BoxUpper k a).val-(dov63RankWidth k-1),lt_of_le_of_lt (Nat.sub_le ..) (dov63BoxUpper k a).isLt⟩

/-- Activity of a path rank, as determined by the pins at the two nodes of a slab. -/
@[expose] def airyBridgeRankActive {n ℓ : ℕ} (δ : ℝ) (z : AiryBridgePins n ℓ)
    (r : Fin ℓ) (i : Fin (n+1)) : Prop :=
  ∃ j : Fin n, (j.castSucc = i ∨ j.succ = i) ∧ airyBridgeCloseEdge δ z r j

theorem measurableSet_airyBridgeRankActive {n ℓ : ℕ} (δ : ℝ) (r : Fin ℓ) (i : Fin (n+1)) :
    MeasurableSet {z : AiryBridgePins n ℓ | airyBridgeRankActive δ z r i} := by
  rw [show {z : AiryBridgePins n ℓ | airyBridgeRankActive δ z r i} = ⋃ j : Fin n,
    {z : AiryBridgePins n ℓ | (j.castSucc = i ∨ j.succ = i) ∧ airyBridgeCloseEdge δ z r j} by
    ext z; simp only [airyBridgeRankActive,mem_ofPred_eq,mem_iUnion]]
  refine MeasurableSet.iUnion fun j ↦ ?_
  by_cases h : j.castSucc = i ∨ j.succ = i
  · simpa only [h,true_and] using (isClosed_airyBridgeCloseEdge δ r j).measurableSet
  · simp only [h,false_and,Set.ofPred_false,MeasurableSet.empty]

theorem dov63PathRank_mem_box {k : ℕ} (a : Fin (dov63RankBlocks k)) (j : Fin (k+1))
    (h : dov63RankBlock k j = a) : dov63PathRank k j ∈ Icc (dov63BoxLower k a) (dov63BoxUpper k a) := by
  let w := dov63RankWidth k
  have hw : 0 < w := Nat.succ_pos _
  have hj : j.val/w = a.val := congrArg Fin.val h
  have hd := Nat.div_add_mod j.val w
  rw [hj] at hd
  have hm := Nat.mod_lt j.val hw
  have h₁ : a.val*w ≤ j.val := by
    rw [Nat.mul_comm] at hd
    omega
  have h₂ : j.val < a.val*w+w := by
    rw [Nat.mul_comm] at hd
    omega
  change (max (w-1) (k-a.val*w)-(w-1) ≤ k-j.val) ∧ k-j.val ≤ max (w-1) (k-a.val*w)
  have hj' := j.isLt
  omega

theorem dov63Box_count_le {k ℓ : ℕ} (δ : ℝ) (z : AiryBridgePins (2*k+1) ℓ)
    (a : Fin (dov63RankBlocks k)) (r : Fin ℓ) :
    (by classical exact ((Finset.univ : Finset (Fin (k+1))).filter fun j ↦
      dov63RankBlock k j = a ∧ airyBridgeRankActive δ z r (dov63PathRank k j)).card) ≤
      airyBridgeActiveRankCount δ z r (dov63BoxLower k a) (dov63BoxUpper k a) := by
  classical
  unfold airyBridgeActiveRankCount
  apply Finset.card_le_card_of_injOn (dov63PathRank k)
  · intro j hj
    obtain ⟨hA,hB⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (dov63PathRank_mem_box a j hA),hB⟩
  · intro j _ l _ h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change k-j.val = k-l.val at h'
    have hj := j.isLt
    have hl := l.isLt
    omega

/-- Bad exterior data for the active rank count in any rank–time box. -/
@[expose] def dov63BoxCountBad (k ℓ : ℕ) (δ N : ℝ) : Set (AiryBridgeExterior (2*k+1) ℓ) :=
  {z | ∃ (a : Fin (dov63RankBlocks k)) (r : Fin ℓ),
    N < (airyBridgeActiveRankCount δ z.1 r (dov63BoxLower k a) (dov63BoxUpper k a):ℝ)}

theorem measurableSet_dov63BoxCountBad (k ℓ : ℕ) (δ N : ℝ) :
    MeasurableSet (dov63BoxCountBad k ℓ δ N) := by
  rw [show dov63BoxCountBad k ℓ δ N = ⋃ a : Fin (dov63RankBlocks k), ⋃ r : Fin ℓ,
    {z : AiryBridgeExterior (2*k+1) ℓ | N <
      (airyBridgeActiveRankCount δ z.1 r (dov63BoxLower k a) (dov63BoxUpper k a):ℝ)} by
      ext z; simp only [dov63BoxCountBad,mem_ofPred_eq,mem_iUnion]]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun r ↦ measurableSet_lt measurable_const ?_
  exact (measurable_of_countable (fun j : ℕ ↦ (j:ℝ))).comp
    ((measurable_airyBridgeActiveRankCount δ r (dov63BoxLower k a) (dov63BoxUpper k a)).comp measurable_fst)

theorem eventually_dov63_log_sq_le : ∀ᶠ k : ℕ in atTop,
    (log ((k+1:ℕ):ℝ))^2 ≤ ((k+1:ℕ):ℝ)^(1/14:ℝ) := by
  have hK : Tendsto (fun k : ℕ ↦ ((k+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : 0 < (1/14:ℝ))).comp_tendsto hK).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h] with k hk
  simpa only [Function.comp_apply,Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),one_mul] using hk

/-- The corrected Proposition 6.7 bounds all boxes at the exponents
`α = 1/7` and `γ = 4/21`. Its corrected threshold becomes twice the
squared logarithm. -/
theorem exists_dov63BoxCountBad_le :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (ℓ : ℕ) (a : ℝ) (T : ℝ≥0),
      let K := ((k+1:ℕ):ℝ)
      let δ := K^(-(1/3:ℝ)-(4/21:ℝ)/4)
      airyBridgeAiryExteriorLaw (2*k+1) ℓ a T (dov63BoxCountBad k ℓ δ (2*(log K)^2)) ≤
        (((k+1)*ℓ:ℕ):ℝ≥0∞)*ENNReal.ofReal (c*exp (-d*(log K)^2)) := by
  obtain ⟨c,d,hc,hd,h⟩ := airyBridge_corrected_proposition_6_7 (α := (1/7:ℝ)) (by norm_num) (by norm_num)
  refine ⟨c,d,hc,hd,?_⟩
  filter_upwards [eventually_dov63_log_sq_le,eventually_ge_atTop (1:ℕ)] with k hk hk₁
  intro ℓ a T K δ
  let ν := airyBridgeAiryExteriorLaw (2*k+1) ℓ a T
  let U (q : Fin (dov63RankBlocks k)) (r : Fin ℓ) := {z : AiryBridgeExterior (2*k+1) ℓ |
    2*(log K)^2 < (airyBridgeActiveRankCount δ z.1 r (dov63BoxLower k q) (dov63BoxUpper k q):ℝ)}
  have hK : 1 < K := by dsimp [K]; exact_mod_cast (show 1 < k+1 by omega)
  have hPer (q : Fin (dov63RankBlocks k)) (r : Fin ℓ) :
      ν (U q r) ≤ ENNReal.ofReal (c*exp (-d*(log K)^2)) := by
    have hm : 0 < (log K)^2 := sq_pos_of_pos (log_pos hK)
    have hi : ⌊K^(1/7:ℝ)⌋₊ ≤ (dov63BoxUpper k q).val := by
      unfold dov63BoxUpper
      simpa only [dov63RankWidth,Nat.add_sub_cancel] using
        (le_max_left (dov63RankWidth k-1) (k-q.val*dov63RankWidth k))
    have hh := h (k := k+1) (n := 2*k+1) (by omega) (4/21) (by norm_num) (by norm_num)
      a T r (dov63BoxUpper k q) ((log K)^2) hm (by norm_num [K] at hk ⊢; exact hk) hi
    dsimp only at hh
    rw [show (1/7:ℝ)-3*(4/21)/4 = 0 by norm_num,rpow_zero,show (1:ℝ)+1 = 2 by norm_num,mul_comm _ (2:ℝ)] at hh
    change (parabolicAiryRankedPathLaw.map (airyBridgeAiryExterior (2*k+1) ℓ a T)) (U q r) ≤ _
    have mU : MeasurableSet (U q r) := measurableSet_lt measurable_const
        ((measurable_of_countable (fun j : ℕ ↦ (j:ℝ))).comp
          ((measurable_airyBridgeActiveRankCount δ r (dov63BoxLower k q) (dov63BoxUpper k q)).comp measurable_fst))
    rw [Measure.map_apply (continuous_airyBridgeAiryExterior (2*k+1) ℓ a T).measurable mU]
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hh
  rw [show dov63BoxCountBad k ℓ δ (2*(log K)^2) = ⋃ q, ⋃ r, U q r by
    ext z; simp only [dov63BoxCountBad,U,mem_ofPred_eq,mem_iUnion]]
  have hB : dov63RankBlocks k ≤ k+1 := Nat.succ_le_succ (Nat.div_le_self _ _)
  calc
    _ ≤ ∑ q : Fin (dov63RankBlocks k), ∑ r : Fin ℓ, ν (U q r) :=
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun q _ ↦ measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : Fin (dov63RankBlocks k), ∑ _ : Fin ℓ, ENNReal.ofReal (c*exp (-d*(log K)^2)) :=
      Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r _ ↦ hPer q r
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      rw [← mul_assoc]
      gcongr

end HalfSpaceKPZ.Polymer
