import AggarwalHuang.FreeBridgeRankHolder
import AggarwalHuang.NoWallGapMesh

/-!
# Simultaneous modulus bounds above the bottom rank
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 550000 in
theorem exists_freeBridge_middleModulus_bound :
    ∃ Q₀ ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (m k : ℕ), k ≤ m →
      ∀ (x y : Fin (m+1) → ℝ) (hx : StrictAnti x) (hy : StrictAnti y)
      (M F : ℝ), 0 ≤ M → 0 ≤ F → (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      ∀ Q ≥ Q₀,
        let W := (freeBrownianBlockLaw x y hx hy : Measure (Block m))
        W (blockMiddleModulusFailure m k (18*(Q+4*(F+M+2*Q))+2*M)) ≤
          ((m+1:ℕ):ℝ≥0∞)*(W (upperBridgeEnvelope F)ᶜ+
            ENNReal.ofReal (C*Real.exp (5*((m+1:ℕ):ℝ)-Q^2/16))) := by
  obtain ⟨Q₀,hQ₀,C,hC,hMod⟩ := exists_freeBridge_subtop_holder
  refine ⟨Q₀,hQ₀,C,hC,?_⟩
  intro m k hk x y hx hy M F hM hF hX hY Q hQ W
  let H := 18*(Q+4*(F+M+2*Q))+2*M
  let q := W (upperBridgeEnvelope F)ᶜ+
    ENNReal.ofReal (C*Real.exp (5*((m+1:ℕ):ℝ)-Q^2/16))
  have hRank (j : ℕ) (hj : j < m) :
      W (rankInteriorHolderFailure ⟨j,Nat.lt_succ_of_lt hj⟩ (1/4) H) ≤ q := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
    subst m
    have hIndex : (⟨j,Nat.lt_succ_of_lt hj⟩ : Fin ((j+1)+l+1)) =
        Fin.castAdd (l+1) (Fin.last j) := Fin.ext rfl
    rw [hIndex]
    have h := hMod j l x y hx hy (1/4) M F (by norm_num) (by norm_num) hM hF hX hY Q hQ
    have hCoeff : 18*(Q+(F+M+2*Q)/(1/4))+2*M = H := by dsimp only [H]; ring
    simp only [hCoeff] at h
    refine h.trans (add_le_add_right ?_ _)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) l]
  let F₀ (i : Fin (m+1)) : Set (Block m) :=
    if i.val < k then rankInteriorHolderFailure i (1/4) H else ∅
  have hU : blockMiddleModulusFailure m k H = ⋃ i, F₀ i := by
    ext p
    simp only [blockMiddleModulusFailure,mem_setOf_eq,mem_iUnion,F₀]
    constructor
    · rintro ⟨i,hi,hp⟩
      exact ⟨i,by rwa [if_pos hi]⟩
    · rintro ⟨i,hi⟩
      by_cases h : i.val < k
      · exact ⟨i,h,by rwa [if_pos h] at hi⟩
      · rw [if_neg h] at hi
        exact (notMem_empty _ hi).elim
  have hF₀ (i : Fin (m+1)) : W (F₀ i) ≤ q := by
    by_cases hi : i.val < k
    · simp only [F₀,if_pos hi]
      exact hRank i.val (hi.trans_le hk)
    · simp only [F₀,if_neg hi,measure_empty]
      exact bot_le
  change W (blockMiddleModulusFailure m k H) ≤ ((m+1:ℕ):ℝ≥0∞)*q
  rw [hU]
  exact (measure_iUnion_fintype_le W F₀).trans
    ((Finset.sum_le_sum fun i _ => hF₀ i).trans_eq (by simp [nsmul_eq_mul]))

end

end AggarwalHuang
