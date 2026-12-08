import SixVertexJams.PhaseExpansion

/-!
# The row-energy straddle

The even quadratic term cancels in the centered symmetric increment,
uniformly for tilts in a compact positive interval.
-/

namespace SixVertexJams

open Set

noncomputable section

theorem rowEnergy_uniform_straddle {q a b : ℝ} (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ u ∈ Icc a b, ∀ t : ℝ, |t| ≤ δ →
        0 < u - t ∧ 0 < u + t ∧
          |rowEnergy q (u + t) - rowEnergy q (u - t) + 2 * t * rowSlope q u| ≤ C * |t| ^ 3 := by
  let δ := min (a / 2) 1
  let G := rowEnergy q
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have ha' : 0 < a / 2 := by positivity
  have hab' : a / 2 < b + 1 := by linarith
  have hc (n : WithTop ℕ∞) (v : ℝ) (hv : v ∈ Icc (a / 2) (b + 1)) :
      ContDiffAt ℝ n G v := (analyticAt_rowEnergy hq (ha'.trans_le hv.1)).contDiffAt
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (continuousOn_iteratedDeriv_on_Icc hab' 3 (hc _)).abs
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans
    (hM (mem_image_of_mem (fun v => |iteratedDeriv 3 G v|) (left_mem_Icc.mpr hab'.le)))
  refine ⟨2 * (M + 1), δ, by positivity, hδ, ?_⟩
  intro u hu t ht
  have hu' : u ∈ Icc (a / 2) (b + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have ht' := le_min_iff.mp ht
  have hplus : u + t ∈ Icc (a / 2) (b + 1) := by
    have hlo := (abs_le.mp ht'.1).1
    have hhi := (abs_le.mp ht'.2).2
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hminus : u - t ∈ Icc (a / 2) (b + 1) := by
    have hhi := (abs_le.mp ht'.1).2
    have hlo := (abs_le.mp ht'.2).1
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨ha'.trans_le hminus.1, ha'.trans_le hplus.1, ?_⟩
  have h₁ : iteratedDeriv 1 G u = -rowSlope q u := by
    rw [iteratedDeriv_one]
    exact deriv_rowEnergy hq (ha.trans_le hu.1)
  let T := fun z : ℝ => G u - z * rowSlope q u + iteratedDeriv 2 G u * z ^ 2 / 2
  have h (z : ℝ) (hz : u + z ∈ Icc (a / 2) (b + 1)) :
      |G (u + z) - T z| ≤ (M + 1) * |z| ^ 3 := by
    have htaylor := abs_taylor_remainder_Icc (n := 2) (M := M + 1) hab' hu' hz (hc _)
      (fun v hv => (hM (mem_image_of_mem (fun w => |iteratedDeriv 3 G w|) hv)).trans (by linarith))
    rw [show u + z - u = z by ring] at htaylor
    norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_zero, h₁] at htaylor
    convert htaylor using 2
    dsimp [T]
    ring
  have hp := h t hplus
  have hn := h (-t) (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, abs_neg] at hn
  change |G (u + t) - G (u - t) + 2 * t * rowSlope q u| ≤ _
  calc
    _ = |(G (u + t) - T t) - (G (u - t) - T (-t))| := by congr 1; dsimp [T]; ring
    _ ≤ |G (u + t) - T t| + |G (u - t) - T (-t)| := abs_sub _ _
    _ ≤ (M + 1) * |t| ^ 3 + (M + 1) * |t| ^ 3 := add_le_add hp hn
    _ = _ := by ring

theorem rowFreeEnergy_uniform_straddle (W : Weights) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ u ∈ Icc a b, ∀ t : ℝ, |t| ≤ δ →
        0 < u - t ∧ 0 < u + t ∧
          |rowFreeEnergy W (u + t) - rowFreeEnergy W (u - t) + 2 * t * stepMean W u| ≤
            C * |t| ^ 3 := by
  simpa only [stepMean_eq_rowSlope] using
    rowEnergy_uniform_straddle (pow_pos (div_pos W.c_pos W.b_pos) 2) ha hab

end

end SixVertexJams
