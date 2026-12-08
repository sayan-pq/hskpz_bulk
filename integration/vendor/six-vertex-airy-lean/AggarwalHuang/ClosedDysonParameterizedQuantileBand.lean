import AggarwalHuang.ClosedDysonParameterizedRankBand
import AggarwalHuang.FiniteClassicalLocationBracketEquivalence

/-!
# Literal finite classical-location bands from true count moments

This count-to-quantile step includes every rank and coincident starting
particles.  The comparison measure has mass `n/k`, as in Section 11.2.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem closedDyson_finiteClassicalLocation_band_tail_of_count_control_parameter
    {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hMass : ν.real univ=(n:ℝ)/(k:ℝ)) {a b : ℝ} (hSupport : ν (Icc a b)ᶜ=0)
    (hContinuous : Continuous (fun s => ν.real (Ici s))) (padding : ℕ)
    {δ M V θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hδ : 0 ≤ δ)
    (hMean : ∀ s : ℝ,|closedDysonCountMean t x s-(k:ℝ)*ν.real (Ici s)| ≤ M)
    (hVar : ∀ s : ℝ,closedDysonCountVariance t x s ≤ V) :
    dysonMotionMeasure t x {y | ¬∀ i : Fin n,
      finiteClassicalLocation ν n ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤ (y i.rev:EReal) ∧
      (y i.rev:EReal) ≤ finiteClassicalLocation ν n ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)} ≤
      ENNReal.ofReal (2*(n:ℝ)*Real.exp (θ^2*V-θ*((padding:ℝ)+1/2-M))) := by
  let Γ (j : ℕ) := upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ))
  have hnPos : 0 < n := by omega
  have hMeans := midrank_countMean_control hnPos hk hMass hSupport hContinuous
    (closedDysonCountMean t x) hMean
  have hBase := closedDyson_rank_band_tail_of_count_control_parameter hn ht x Γ padding hθ hMeans
    (fun j _ => hVar (Γ j))
  apply (measure_mono ?_).trans hBase
  intro y hBad
  by_contra hGood
  have hNatural : ∀ i : Fin n,
      (padding ≤ i.val → y i.rev ≤ Γ (i.val-padding)) ∧
      (i.val+padding < n → Γ (i.val+padding) ≤ y i.rev) := by
    simpa only [mem_setOf_eq,not_not] using hGood
  apply hBad
  apply (finiteClassicalLocation_brackets_iff_real_midrank hnPos hk hMass (fun i => y i.rev) δ).mpr
  intro i
  constructor
  · intro hRank
    exact (sub_le_self (Γ (i.val+padding)) hδ).trans ((hNatural i).2 hRank)
  · intro hRank
    exact ((hNatural i).1 hRank).trans (le_add_of_nonneg_right hδ)

end
end AggarwalHuang
