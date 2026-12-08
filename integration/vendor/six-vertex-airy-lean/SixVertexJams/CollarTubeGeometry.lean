import SixVertexJams.CollarTubeComparison
import SixVertexJams.BrownianBridge
import Mathlib.Topology.MetricSpace.Lipschitz

namespace SixVertexJams.RowBridge

open Brownian Set
open scoped BigOperators

noncomputable section

/-- Piecewise-affine lift to a plateau on the middle third. -/
def collarPlateau (t : UnitTime) : ℝ :=
  min 1 (min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))))

theorem collarPlateau_lipschitz : LipschitzWith 3 collarPlateau := by
  have hL : LipschitzWith 3 (fun t : UnitTime => 3 * (t : ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    change dist (3 * (t : ℝ)) (3 * (s : ℝ)) ≤ (3 : ℝ) * dist (t : ℝ) (s : ℝ)
    simp only [Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have hR : LipschitzWith 3 (fun t : UnitTime => 3 * (1 - (t : ℝ))) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    change dist (3 * (1 - (t : ℝ))) (3 * (1 - (s : ℝ))) ≤ (3 : ℝ) * dist (t : ℝ) (s : ℝ)
    simp only [Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      show 1 - (t : ℝ) - (1 - (s : ℝ)) = (s : ℝ) - (t : ℝ) by ring, abs_sub_comm (s : ℝ)]
  simpa only [collarPlateau, max_self] using (hL.min hR).const_min 1

theorem collarPlateau_eq_one {t : UnitTime} (ht : (t : ℝ) ∈ Icc (1 / 3) (2 / 3)) :
    collarPlateau t = 1 := by
  unfold collarPlateau
  apply min_eq_left
  exact le_min (by linarith only [ht.1]) (by linarith only [ht.2])

/-- Disjoint lifted target profiles, each one unit above the next. -/
def collarTubeTarget {m : ℕ} (M : ℝ) (j : Fin (m + 1)) : UnitPath :=
  ⟨fun t => -M - 2 - j.val + (2 * M + 5 + m) * collarPlateau t,
    continuous_const.add (continuous_const.mul collarPlateau_lipschitz.continuous)⟩

@[simp] theorem collarTubeTarget_zero {m : ℕ} (M : ℝ) (j : Fin (m + 1)) :
    collarTubeTarget M j unitTimeZero = -M - 2 - j.val := by
  simp [collarTubeTarget, collarPlateau, unitTimeZero]

@[simp] theorem collarTubeTarget_one {m : ℕ} (M : ℝ) (j : Fin (m + 1)) :
    collarTubeTarget M j unitTimeOne = -M - 2 - j.val := by
  simp [collarTubeTarget, collarPlateau, unitTimeOne]

theorem collarTubeTarget_gap {m : ℕ} (M : ℝ) (j : Fin m) (t : UnitTime) :
    collarTubeTarget M j.castSucc t = collarTubeTarget M j.succ t + 1 := by
  change -M - 2 - (j.val : ℝ) + (2 * M + 5 + m) * collarPlateau t =
    -M - 2 - ((j.val + 1 : ℕ) : ℝ) + (2 * M + 5 + m) * collarPlateau t + 1
  push_cast
  ring

theorem collarTubeTarget_bottom_middle {m : ℕ} (M : ℝ) {t : UnitTime}
    (ht : (t : ℝ) ∈ Icc (1 / 3) (2 / 3)) :
    collarTubeTarget M (Fin.last m) t = M + 3 := by
  change -M - 2 - (m : ℝ) + (2 * M + 5 + m) * collarPlateau t = _
  rw [collarPlateau_eq_one ht]
  ring

/-- A scalar bridge inside the chosen tube at every mesh point. -/
def inCollarTube {n B : ℕ} (o : ℤ) (a v R : ℝ) (grid : Fin (n + 1) → UnitTime)
    (f : UnitPath) (x : Array 0 n B) : Prop :=
  ∀ t : Fin (n + 1), |rescaleColumn a v R t (column o (x (0, t))) - f (grid t)| ≤ 1 / 8

/-- The piecewise-linear tube geometry used to lift the middle segment in
Lemma 6.4. The stochastic input is the family of scalar tube probabilities. -/
theorem CollarCut.prod_collarTube_le_meanAcceptance {m n B : ℕ} (J : CollarCut n)
    (W : Weights) (hW : W.admissible) (o : ℤ) (D F : Data m n B)
    (hUpper : D.upper = Wall.absent n) (hFLower : F.lower = Wall.absent n) (hFUpper : F.upper = Wall.absent n)
    (hStart : ∀ j, F.start j ≤ D.start j) (hFinish : ∀ j, F.finish j ≤ D.finish j)
    (hOut : 0 < partition W o (D.collar J))
    {M a v R : ℝ} (hR : 0 < R) (hTrend : v < R * (3 / 8))
    (grid : Fin (n + 1) → UnitTime)
    (hGrid : ∀ t, J.left ≤ t → t ≤ J.right → (grid t : ℝ) ∈ Icc (1 / 3) (2 / 3))
    (hSmall : ∀ (j : Fin (m + 1)) (t : Fin n),
      collarTubeTarget M j (grid t.succ) - collarTubeTarget M j (grid t.castSucc) ≤ 1 / 8)
    (hWall : ∀ t : Fin (n + 1), rescaleColumn a v R t (D.lower.height t) ≤ M)
    (hScalar : ∀ j, 0 < partition W o (F.rankBridge j))
    (hEvents : ∀ j, (0 : ℝ) < (by classical
      exact eventProbability W o (F.rankBridge j) (inCollarTube o a v R grid (collarTubeTarget M j)))) :
    (by classical exact ∏ j, eventProbability W o (F.rankBridge j) (inCollarTube o a v R grid (collarTubeTarget M j))) ≤
      partition W o D / partition W o (D.collar J) := by
  classical
  let E (j : Fin (m + 1)) := inCollarTube (B := B) o a v R grid (collarTubeTarget M j)
  let C (x : Array m n B) : Prop :=
    ∀ t : Fin (n + 1), J.left ≤ t → t ≤ J.right →
      M + 2 < rescaleColumn a v R t (column o (x (Fin.last m, t)))
  refine J.prod_tubeProbability_le_meanAcceptance W hW o D F hUpper
    (J.free_ordered_collar D F hFLower hFUpper hStart hFinish) hOut E hScalar hEvents ?_ C ?_ ?_ ?_
  · intro x hx
    apply strictInteractionGaps_of_scaled_margins o F x (a := a) hR (by norm_num : (0 : ℝ) < 3 / 8) hTrend
    · intro j t
      have h₀ := (abs_le.mp (hx j.succ t)).2
      have h₁ := (abs_le.mp (hx j.castSucc t)).1
      simp only [rankPath] at h₀ h₁
      linarith only [h₀, h₁, collarTubeTarget_gap M j (grid t)]
    · exact fun h => False.elim (h hFLower)
    · exact fun h => False.elim (h hFUpper)
    · intro j t
      have h₀ := (abs_le.mp (hx j t.succ)).2
      have h₁ := (abs_le.mp (hx j t.castSucc)).1
      simp only [rankPath] at h₀ h₁
      linarith only [h₀, h₁, hSmall j t]
    · exact fun h => False.elim (h hFLower)
  · intro x y hxy hx t ht₀ ht₁
    have hc : column o (x (Fin.last m, t)) ≤ column o (y (Fin.last m, t)) := by
      unfold column
      exact add_le_add_left (by exact_mod_cast (show (x (Fin.last m, t)).val ≤ (y (Fin.last m, t)).val from hxy _)) _
    apply (hx t ht₀ ht₁).trans_le
    unfold rescaleColumn
    apply div_le_div_of_nonneg_right _ hR.le
    exact (sub_le_sub_right (sub_le_sub_right (by exact_mod_cast hc) a) _)
  · intro x hx
    apply J.middleWeight_eq_one_of_affine_separation W o D x
      (a := a + M * R) (v := v) (gap := 2 * R) (by positivity) (by linarith only [hTrend, hR])
    · intro t
      have h : ((D.lower.height t : ℝ) - a - v * t.val) / R ≤ M := hWall t
      have hh := (div_le_iff₀ hR).mp h
      linarith only [hh]
    · intro t ht₀ ht₁
      have h : M + 2 < ((column o (x (Fin.last m, t)) : ℝ) - a - v * t.val) / R := hx t ht₀ ht₁
      have hh := (lt_div_iff₀ hR).mp h
      linarith only [hh]
  · intro x hx t ht₀ ht₁
    have hh := (abs_le.mp (hx (Fin.last m) t)).1
    simp only [rankPath] at hh
    linarith only [hh, collarTubeTarget_bottom_middle (m := m) M (hGrid t ht₀ ht₁)]

end

end SixVertexJams.RowBridge
