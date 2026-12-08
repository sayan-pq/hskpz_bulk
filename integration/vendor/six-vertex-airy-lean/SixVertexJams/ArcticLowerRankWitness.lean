import SixVertexJams.ArcticEnsembleScaling
import SixVertexJams.FreeBridgeWallComparison

namespace SixVertexJams

open scoped BigOperators

noncomputable section

namespace Gibbs

theorem probabilityOn_compl_of_partition_pos {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (E : Ω → Prop) [DecidablePred E] (hS : 0 < ∑ x ∈ S, w x) :
    probabilityOn S w (fun x => ¬ E x) = 1 - probabilityOn S w E := by
  unfold probabilityOn
  have h := Finset.sum_filter_add_sum_filter_not S E w
  have he : (∑ x ∈ S.filter E, w x) / (∑ x ∈ S, w x) +
      (∑ x ∈ S.filter (fun x => ¬ E x), w x) / (∑ x ∈ S, w x) = 1 := by
    rw [← add_div, h, div_self hS.ne']
  linarith only [he]

/-- A low conditional probability of an event on a visible set forces that
set to be rare whenever the event is likely unconditionally. -/
theorem probabilityOn_observed_le_compl_div_of_fiber_bound {Ω Key : Type*} [Fintype Ω]
    (observe : Ω → Key) (G : Key → Prop) (E : Ω → Prop) (w : Ω → ℝ)
    (hw : ∀ x, 0 < w x) (hTotal : 0 < ∑ x, w x)
    {p : ℝ} (hp : p < 1)
    (hLocal : ∀ x, G (observe x) →
      (@probabilityOn Ω (@fiber Ω Key _ (Classical.decEq _) observe (observe x)) w E
        (Classical.decPred E)) ≤ p) :
    (by classical exact probabilityOn Finset.univ w (fun x => G (observe x))) ≤
      (@probabilityOn Ω Finset.univ w (fun x => ¬ E x) (Classical.decPred _)) / (1 - p) := by
  classical
  let q := 1 - p
  have hq : 0 < q := sub_pos.mpr hp
  let R : CollarWeights Ω Key :=
    { observe := observe
      base := w
      outer := fun _ => 1
      inner := fun x => if ¬ E x then 1 else 0 }
  have hA (x : Ω) (hx : G (observe x)) : q ≤ R.acceptance (observe x) := by
    have hF : 0 < ∑ y ∈ @fiber Ω Key _ (Classical.decEq _) observe (observe x), w y :=
      (hw x).trans_le (Finset.single_le_sum (fun y _ => (hw y).le) (by simp))
    have hEq : R.acceptance (observe x) =
        probabilityOn (@fiber Ω Key _ (Classical.decEq _) observe (observe x)) w (fun x => ¬ E x) := by
      unfold CollarWeights.acceptance probabilityOn
      apply congrArg (fun y : ℝ => y / _)
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : E y <;> simp [R, hy]
    rw [hEq, probabilityOn_compl_of_partition_pos _ _ E hF]
    linarith only [hLocal x hx]
  have hI := R.sum_observed_full_eq_acceptance (fun x => (hw x).le) G
  have hMass : q * (∑ x : Ω, if G (observe x) then w x else 0) ≤
      ∑ x : Ω, if ¬ E x then w x else 0 := by
    calc
      _ ≤ ∑ x : Ω, if G (R.observe x) then R.acceptance (R.observe x) * R.outerWeight x else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : G (observe x)
        · simp only [CollarWeights.outerWeight, R, hx, if_true, mul_one]
          exact mul_le_mul_of_nonneg_right (hA x hx) (hw x).le
        · simp [R, hx]
      _ = _ := hI.symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : G (observe x) <;> by_cases he : E x <;>
          simp [CollarWeights.fullWeight, CollarWeights.outerWeight, R, hx, he, (hw x).le]
  unfold probabilityOn
  rw [Finset.sum_filter, Finset.sum_filter]
  apply (le_div_iff₀ hq).mpr
  have h := div_le_div_of_nonneg_right hMass hTotal.le
  change _ ≤ _ / ∑ x : Ω, w x
  convert h using 1
  · ring
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : E x <;> simp [he]

end Gibbs

namespace WindowLowerTail

open Spectral Probe

/-- The midpoint of a chord through two points near the parabola is
strictly below its midpoint by the quadratic chord deficit. -/
theorem parabola_chord_midpoint_below (a b x y K D : ℝ)
    (hx : x ≤ -a ^ 2 + K + 1) (hy : y ≤ -b ^ 2 + K + 1)
    (hGap : 2 * K + 3 + D * Real.sqrt (b - a) < (b - a) ^ 2 / 4) :
    (x + y) / 2 + D * Real.sqrt (b - a) < -((a + b) / 2) ^ 2 - K - 1 := by
  have hChord : (a ^ 2 + b ^ 2) / 2 = ((a + b) / 2) ^ 2 + (b - a) ^ 2 / 4 := by ring
  linarith only [hx, hy, hChord, hGap]

/-- A sufficiently wide interval makes the quadratic chord deficit
dominate the diffusive fluctuations of the free bridge. -/
theorem exists_parabola_chord_deficit (K D : ℝ) :
    ∃ d > 0, 2 * K + 3 + D * Real.sqrt d < d ^ 2 / 4 := by
  let a := |2 * K + 3| + |D| + 1
  let d := 4 * a + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith only [abs_nonneg (2 * K + 3), abs_nonneg D]
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hs : Real.sqrt d ≤ d := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have hD : D * Real.sqrt d ≤ |D| * d :=
    (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.sqrt_nonneg d)).trans
      (mul_le_mul_of_nonneg_left hs (abs_nonneg D))
  refine ⟨d, by linarith, ?_⟩
  have hA := mul_le_mul_of_nonneg_left hd (abs_nonneg (2 * K + 3))
  have hD' : a * d < d ^ 2 / 4 := by dsimp only [d]; nlinarith
  dsimp only [a] at hD'
  nlinarith only [hD, hA, le_abs_self (2 * K + 3), hD', hd]

set_option maxHeartbeats 850000 in
/-- Finite top-block witness estimate. On a low exterior wall the conditional
law is bounded by the free bridge law divided by its clearance probability. -/
theorem probability_low_wall_le_midpoint_failure {N m n : ℕ}
    (B : Resampling.Block N m n) (hTop : B.firstRank = 0) (W : Weights) (hW : W.admissible)
    (good : RowBridge.Data m n N → Prop) (E : RowBridge.Array m n N → Prop)
    {a v gap κ p : ℝ} (hgap : 0 ≤ gap) (hv : v ≤ gap) (hκ : 0 < κ) (hp : p < κ)
    (hWall : ∀ σ : Configuration N, let D := B.data (Configuration.pathCoordinatesEquiv N σ)
      good D → ∀ t : Fin (n + 1), (D.lower.height t : ℝ) ≤ a + v * t.val)
    (hFree : ∀ σ : Configuration N, let D := B.data (Configuration.pathCoordinatesEquiv N σ)
      good D → 0 < RowBridge.partition W 0 D.free ∧
      (by classical exact κ ≤ RowBridge.eventProbability W 0 D.free (fun x =>
        ∀ t : Fin (n + 1), a + v * t.val + gap < (RowBridge.column 0 (x (Fin.last m, t)) : ℝ))) ∧
      (by classical exact RowBridge.eventProbability W 0 D.free E ≤ p)) :
    probabilityOnConfigurations W (fun σ => good (B.data (Configuration.pathCoordinatesEquiv N σ))) ≤
      probabilityOnConfigurations W (fun σ => ¬ E (B.extract (Configuration.pathCoordinatesEquiv N σ))) / (1 - p / κ) := by
  classical
  let key (σ : Configuration N) := B.exterior (Configuration.pathCoordinatesEquiv N σ)
  let G (e : B.ExteriorPoint → Fin N) := ∃ σ : Configuration N, key σ = e ∧
    good (B.data (Configuration.pathCoordinatesEquiv N σ))
  have heq (σ : Configuration N) : G (key σ) ↔ good (B.data (Configuration.pathCoordinatesEquiv N σ)) := by
    refine ⟨?_, fun h => ⟨σ, rfl, h⟩⟩
    rintro ⟨τ, hτ, hG⟩
    rw [← B.data_eq_of_exterior hτ]
    exact hG
  have hProp : (fun σ : Configuration N => good (B.data (Configuration.pathCoordinatesEquiv N σ))) =
      (fun σ => G (key σ)) := funext fun σ => propext (heq σ).symm
  rw [hProp]
  unfold probabilityOnConfigurations
  apply Gibbs.probabilityOn_observed_le_compl_div_of_fiber_bound key G _
    (Configuration.weight W) (Configuration.weight_pos W) (Configuration.partition_pos N W)
    ((div_lt_one hκ).mpr hp)
  intro σ hG
  let D := B.data (Configuration.pathCoordinatesEquiv N σ)
  have hD : good D := (heq σ).mp hG
  obtain ⟨hPart, hClear, hTail⟩ := hFree σ hD
  have hFiber : @Gibbs.fiber _ _ _ (Classical.decEq _) key (key σ) = B.configurationFiberFinset σ := by
    ext τ
    rw [@Gibbs.mem_fiber _ _ _ (Classical.decEq _) key (key σ) τ, B.mem_configurationFiberFinset]
    rfl
  rw [hFiber, B.conditional_eq_rowBridge W σ E]
  have hUp : D.upper = RowBridge.Wall.absent n := by
    simp [D, Resampling.Block.data, hTop, RowBridge.Wall.absent]
  refine (RowBridge.eventProbability_wall_le_free_div W hW 0 D hPart _ E hκ hClear ?_).trans
    (div_le_div_of_nonneg_right hTail hκ.le)
  intro x hx
  exact RowBridge.weight_eq_free_of_lower_affine_clearance W 0 D hUp x hgap hv (hWall σ hD) hx

end WindowLowerTail

end

end SixVertexJams
