import AggarwalHuang.DeformedDysonCountBracketTail

/-!
# A finite-dimensional gap bound with explicit error and probability

The actual count brackets imply a rank tail at each of the two ranks
of a gap.  A union bound over the upper half of the particles gives
the exact dimension factor, while keeping the spatial error free.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem dysonMotionMeasure_spectralGapFailure_le_of_count_brackets
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) (x : strictChamber n)
    (γ : Fin n → ℝ) (R ε η a : ℝ) (hε : 0 ≤ ε) (hη : 2*ε ≤ η)
    (hGeom : ∀ i j : Fin n,i < j → j.val < n/2 →
      γ i-γ j ≤ R*(onScaleRankHeight j-onScaleRankHeight i))
    (hBrackets : ∀ i : Fin n,i.val < n/2 →
      let e := ε*onScaleInverseRank i
      (deformedDysonCountMean t x.val (γ i+e)+deformedDysonCountVariance t x.val (γ i+e)+a ≤
        (i.val:ℝ)+1 ∨ deformedDysonCountMean t x.val (γ i+e) ≤ Real.exp (-a)) ∧
      (i.val:ℝ)+deformedDysonCountVariance t x.val (γ i-e)+a ≤
        deformedDysonCountMean t x.val (γ i-e)) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩ (spectralGapFailure n R η) ≤
      ENNReal.ofReal (2*(n:ℝ)*Real.exp (-a)) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  let I := {i : Fin n // i.val < n/2}
  let E (i : I) := {y : Fin n → ℝ | ε*onScaleInverseRank i.val < |y i.val.rev-γ i.val|}
  have hEach (i : I) : μ (E i) ≤ ENNReal.ofReal (2*Real.exp (-a)) :=
    deformedDyson_rank_tail_of_count_brackets hn ht x i.val (γ i.val)
      (ε*onScaleInverseRank i.val) a (hBrackets i.val i.property).1 (hBrackets i.val i.property).2
  have hSub := spectralGapFailure_subset_rankFailures hε hη hGeom
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ E).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => hEach i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hCard : (Fintype.card I:ℝ≥0∞) ≤ (n:ℝ≥0∞) := by
    exact_mod_cast ((Fintype.card_subtype_le (fun i : Fin n => i.val < n/2)).trans_eq (Fintype.card_fin n))
  refine (mul_le_mul_left hCard _).trans_eq ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  congr 1
  ring

theorem two_mul_count_gaussian_failure_le
    {n : ℕ} (hn : 0 < n) (hLog : 2 ≤ Real.log (n:ℝ)) :
    2*(n:ℝ)*Real.exp (-(Real.log (n:ℝ))^2) ≤
      2*Real.exp (-(1/2:ℝ)*(Real.log (n:ℝ))^2) := by
  let L := Real.log (n:ℝ)
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hL : 2 ≤ L := hLog
  change 2*(n:ℝ)*Real.exp (-L^2) ≤ 2*Real.exp (-(1/2:ℝ)*L^2)
  rw [mul_assoc,← Real.exp_log hN,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  change Real.log (n:ℝ)+ -L^2 ≤ -(1/2:ℝ)*L^2
  change L+ -L^2 ≤ -(1/2:ℝ)*L^2
  nlinarith only [hL]

end
end AggarwalHuang
