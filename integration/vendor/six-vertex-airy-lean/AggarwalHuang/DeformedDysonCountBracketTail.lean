import AggarwalHuang.DeformedDysonRankFromCounts

/-!
# A rank tail with an expected-count alternative

The count at the upper threshold may be exponentially small, even
when its classical quantile lies beyond the edge.  Combining that
alternative with the signed count bounds gives the same two-sided
rank tail with its explicit exponential coefficient.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem deformedDyson_rank_tail_of_count_brackets
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) (x : strictChamber n)
    (i : Fin n) (γ ε a : ℝ)
    (hPlus : deformedDysonCountMean t x.val (γ+ε)+
        deformedDysonCountVariance t x.val (γ+ε)+a ≤ (i.val:ℝ)+1 ∨
      deformedDysonCountMean t x.val (γ+ε) ≤ Real.exp (-a))
    (hMinus : (i.val:ℝ)+deformedDysonCountVariance t x.val (γ-ε)+a ≤
      deformedDysonCountMean t x.val (γ-ε)) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩ {y | ε < |y i.rev-γ|} ≤
      ENNReal.ofReal (2*Real.exp (-a)) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  let rA := deformedDysonCountVariance t x.val (γ+ε)+a
  let rB := deformedDysonCountVariance t x.val (γ-ε)+a
  have hRB : deformedDysonCountVariance t x.val (γ-ε)-rB = -a := by dsimp only [rB]; ring
  have hBound : μ {y | ε < |y i.rev-γ|} ≤
      ENNReal.ofReal (Real.exp (-a))+ENNReal.ofReal (Real.exp (-a)) := by
    rcases hPlus with hPlus | hPlus
    · have hRA : deformedDysonCountVariance t x.val (γ+ε)-rA = -a := by dsimp only [rA]; ring
      have h := deformedDyson_rank_tail_of_counts hn ht x i γ ε rA rB
        (by dsimp only [rA]; linarith only [hPlus])
        (by dsimp only [rB]; linarith only [hMinus])
      simpa only [hRA,hRB] using h
    · have hUpper := (deformedDyson_upper_rank_tail_le_mean ht x i (γ+ε)).trans
        (ENNReal.ofReal_le_ofReal hPlus)
      have hLower := deformedDyson_lower_rank_tail_of_count hn ht x i (γ-ε) rB
        (by dsimp only [rB]; linarith only [hMinus])
      rw [hRB] at hLower
      have hSub : {y : Fin n → ℝ | ε < |y i.rev-γ|} ⊆
          {y | γ+ε < y i.rev} ∪ {y | y i.rev < γ-ε} := by
        intro y hy
        change ε < |y i.rev-γ| at hy
        rw [lt_abs] at hy
        rcases hy with h | h
        · left
          change γ+ε < y i.rev
          linarith only [h]
        · right
          change y i.rev < γ-ε
          linarith only [h]
      exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hUpper hLower))
  refine hBound.trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  congr 1
  ring

end
end AggarwalHuang
