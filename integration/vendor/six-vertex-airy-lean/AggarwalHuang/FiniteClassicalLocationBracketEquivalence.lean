import AggarwalHuang.RandomSourceProfileClassicalReduction

/-!
# Exact finite-rank and real quantile bracket equivalence

The extended-real conventions remove the lower or upper constraint
precisely when its shifted rank exits the block.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem finiteClassicalLocation_brackets_iff_real_midrank
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    (X : Fin n → ℝ) (δ : ℝ) :
    (∀ i : Fin n,
      finiteClassicalLocation ν n ((i.val:ℤ)+1+(p:ℤ))-(δ:EReal) ≤ (X i:EReal) ∧
      (X i:EReal) ≤ finiteClassicalLocation ν n ((i.val:ℤ)+1-(p:ℤ))+(δ:EReal)) ↔
    (∀ i : Fin n,
      (i.val+p < n →
        upperTailQuantile (fun s => ν.real (Ici s)) ((((i.val+p:ℕ):ℝ)+1/2)/(k:ℝ))-δ ≤ X i) ∧
      (p ≤ i.val → X i ≤
        upperTailQuantile (fun s => ν.real (Ici s)) ((((i.val-p:ℕ):ℝ)+1/2)/(k:ℝ))+δ)) := by
  constructor
  · intro hBand
    exact real_midrank_brackets_of_finiteClassicalLocation hn hk hMass X δ hBand
  · intro hBand i
    constructor
    · by_cases hRank : i.val+p < n
      · have hIndex : (i.val:ℤ)+1+(p:ℤ)=((i.val+p:ℕ):ℤ)+1 := by omega
        rw [hIndex,finiteClassicalLocation_nat_midrank hn hk hMass (i.val+p) hRank,
          ←EReal.coe_sub]
        exact EReal.coe_le_coe_iff.mpr ((hBand i).1 hRank)
      · have hPositive : ¬(i.val:ℤ)+1+(p:ℤ) < 1 := by omega
        have hBeyond : (n:ℤ) < (i.val:ℤ)+1+(p:ℤ) := by omega
        simp only [finiteClassicalLocation,if_neg hPositive,if_pos hBeyond,
          EReal.bot_sub,bot_le]
    · by_cases hRank : p ≤ i.val
      · have hIndex : (i.val:ℤ)+1-(p:ℤ)=((i.val-p:ℕ):ℤ)+1 := by omega
        rw [hIndex,finiteClassicalLocation_nat_midrank hn hk hMass (i.val-p) (by omega),
          ←EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr ((hBand i).2 hRank)
      · have hBefore : (i.val:ℤ)+1-(p:ℤ) < 1 := by omega
        simp only [finiteClassicalLocation,if_pos hBefore,EReal.top_add_coe,le_top]

end
end AggarwalHuang
