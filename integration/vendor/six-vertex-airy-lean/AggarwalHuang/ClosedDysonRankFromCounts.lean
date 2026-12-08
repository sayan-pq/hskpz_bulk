import AggarwalHuang.ClosedDysonCountConcentration

/-!
# Rank bands from the true count moments at closed Dyson sources

The simultaneous estimate retains the vacuous inequalities at ranks
outside the block.  Only the actual count mean and variance enter its
quantitative hypotheses.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem closedDyson_upper_rank_tail_of_count {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (i : Fin n) (s r : ℝ)
    (hMean : closedDysonCountMean t x s+r ≤ (i.val:ℝ)+1) :
    dysonMotionMeasure t x {y | s < y i.rev} ≤
      ENNReal.ofReal (Real.exp (closedDysonCountVariance t x s-r)) := by
  let μ := dysonMotionMeasure t x
  let F := {y : Fin n → ℝ | r ≤ (1:ℝ)*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s)}
  have hSub : ∀ᵐ y ∂μ,y ∈ {y : Fin n → ℝ | s < y i.rev} → y ∈ F := by
    filter_upwards [ae_mem_strictChamber_dysonMotionMeasure t x] with y hy hFail
    have hAnti : Antitone (y ∘ Fin.rev) := fun j k hjk =>
      (show StrictMono y from hy).monotone (Fin.rev_le_rev.mpr hjk)
    have hCount : (i.val:ℝ)+1 ≤ (gueCountAbove s (y ∘ Fin.rev):ℝ) := by
      exact_mod_cast rank_succ_le_gueCountAbove hAnti hFail
    rw [show y ∘ Fin.rev = y ∘ Fin.revPerm from rfl,gueCountAbove_reindex] at hCount
    change r ≤ 1*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s)
    linarith only [hCount,hMean]
  apply (measure_mono_ae hSub).trans
  simpa only [F,one_pow,one_mul] using closedDysonCount_signed_tail hn ht x s r 1
    (Or.inl rfl) (θ := 1) ⟨zero_le_one,le_rfl⟩

theorem closedDyson_lower_rank_tail_of_count {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (i : Fin n) (s r : ℝ)
    (hMean : (i.val:ℝ)+r ≤ closedDysonCountMean t x s) :
    dysonMotionMeasure t x {y | y i.rev < s} ≤
      ENNReal.ofReal (Real.exp (closedDysonCountVariance t x s-r)) := by
  let μ := dysonMotionMeasure t x
  let F := {y : Fin n → ℝ | r ≤ (-1:ℝ)*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s)}
  have hSub : ∀ᵐ y ∂μ,y ∈ {y : Fin n → ℝ | y i.rev < s} → y ∈ F := by
    filter_upwards [ae_mem_strictChamber_dysonMotionMeasure t x] with y hy hFail
    have hAnti : Antitone (y ∘ Fin.rev) := fun j k hjk =>
      (show StrictMono y from hy).monotone (Fin.rev_le_rev.mpr hjk)
    have hCount : (gueCountAbove s (y ∘ Fin.rev):ℝ) ≤ (i.val:ℝ) := by
      exact_mod_cast gueCountAbove_le_rank hAnti hFail.le
    rw [show y ∘ Fin.rev = y ∘ Fin.revPerm from rfl,gueCountAbove_reindex] at hCount
    change r ≤ -1*((gueCountAbove s y:ℝ)-closedDysonCountMean t x s)
    linarith only [hCount,hMean]
  apply (measure_mono_ae hSub).trans
  simpa only [F,one_pow,one_mul] using closedDysonCount_signed_tail hn ht x s r (-1)
    (Or.inr rfl) (θ := 1) ⟨zero_le_one,le_rfl⟩

theorem closedDyson_rank_band_tail_of_count_control {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (Γ : ℕ → ℝ) (padding : ℕ) {M V : ℝ}
    (hMean : ∀ j < n,|closedDysonCountMean t x (Γ j)-((j:ℝ)+1/2)| ≤ M)
    (hVar : ∀ j < n,closedDysonCountVariance t x (Γ j) ≤ V) :
    dysonMotionMeasure t x {y | ¬∀ i : Fin n,
      (padding ≤ i.val → y i.rev ≤ Γ (i.val-padding)) ∧
      (i.val+padding < n → Γ (i.val+padding) ≤ y i.rev)} ≤
      ENNReal.ofReal (2*(n:ℝ)*Real.exp (V+M-(padding:ℝ)-1/2)) := by
  let μ := dysonMotionMeasure t x
  let e := Real.exp (V+M-(padding:ℝ)-1/2)
  let F (i : Fin n) : Set (Fin n → ℝ) :=
    {y | (padding ≤ i.val ∧ Γ (i.val-padding) < y i.rev) ∨
      (i.val+padding < n ∧ y i.rev < Γ (i.val+padding))}
  have hUpper (i : Fin n) : μ {y | padding ≤ i.val ∧ Γ (i.val-padding) < y i.rev} ≤
      ENNReal.ofReal e := by
    by_cases hRank : padding ≤ i.val
    · have hM := (abs_le.mp (hMean (i.val-padding) (by omega))).2
      rw [Nat.cast_sub hRank] at hM
      have hR : closedDysonCountMean t x (Γ (i.val-padding))+((padding:ℝ)+1/2-M) ≤ (i.val:ℝ)+1 := by
        linarith only [hM]
      have h := closedDyson_upper_rank_tail_of_count hn ht x i (Γ (i.val-padding))
        ((padding:ℝ)+1/2-M) hR
      simp only [hRank,true_and]
      exact h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        linarith only [hVar (i.val-padding) (by omega)])))
    · simp only [hRank,false_and,setOf_false,measure_empty]
      exact zero_le
  have hLower (i : Fin n) : μ {y | i.val+padding < n ∧ y i.rev < Γ (i.val+padding)} ≤
      ENNReal.ofReal e := by
    by_cases hRank : i.val+padding < n
    · have hM := (abs_le.mp (hMean (i.val+padding) hRank)).1
      rw [Nat.cast_add] at hM
      have hR : (i.val:ℝ)+((padding:ℝ)+1/2-M) ≤ closedDysonCountMean t x (Γ (i.val+padding)) := by
        linarith only [hM]
      have h := closedDyson_lower_rank_tail_of_count hn ht x i (Γ (i.val+padding))
        ((padding:ℝ)+1/2-M) hR
      simp only [hRank,true_and]
      exact h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        linarith only [hVar (i.val+padding) hRank])))
    · simp only [hRank,false_and,setOf_false,measure_empty]
      exact zero_le
  have hF (i : Fin n) : μ (F i) ≤ ENNReal.ofReal (2*e) := by
    exact (measure_union_le _ _).trans ((add_le_add (hUpper i) (hLower i)).trans_eq (by
      rw [←ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
      congr 1
      ring))
  have hSub : {y : Fin n → ℝ | ¬∀ i : Fin n,
      (padding ≤ i.val → y i.rev ≤ Γ (i.val-padding)) ∧
      (i.val+padding < n → Γ (i.val+padding) ≤ y i.rev)} ⊆ ⋃ i,F i := by
    intro y hBad
    by_contra hNot
    apply hBad
    intro i
    constructor
    · intro hRank
      by_contra hFail
      exact hNot (mem_iUnion.mpr ⟨i,Or.inl ⟨hRank,lt_of_not_ge hFail⟩⟩)
    · intro hRank
      by_contra hFail
      exact hNot (mem_iUnion.mpr ⟨i,Or.inr ⟨hRank,lt_of_not_ge hFail⟩⟩)
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ F).trans
    ((Finset.sum_le_sum fun i _ => hF i).trans_eq ?_))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [e]
  ring

end
end AggarwalHuang
