import SixVertexJams.ArcticLargeDeviation
import SixVertexJams.FixedRowVariational

/-!
# The exponential moment of a fixed row

The optimizer of the fixed-row rate determines both bounds. Its tangent
parameters give the upper bound from the exact joint transform, and its
abscissa gives the lower bound from the fixed-row tail limit.
-/

namespace SixVertexJams.Probe

open Set Filter Spectral
open scoped Topology BigOperators

noncomputable section

/-- The exponential moment of the outer path at a fixed row. -/
def fixedRowMoment {n : ℕ} (W : Weights) (r : Fin (n + 1)) (k : ℝ) : ℝ :=
  ∑ σ : Configuration (n + 1), σ.probability W * Real.exp (k * (exitPosition σ r : ℝ))

def fixedRowLogMoment {n : ℕ} (W : Weights) (r : Fin (n + 1)) (k : ℝ) : ℝ :=
  Real.log (fixedRowMoment W r k) / (n + 1 : ℝ)

theorem fixedRowMoment_pos {n : ℕ} (W : Weights) (r : Fin (n + 1)) (k : ℝ) :
    0 < fixedRowMoment W r k := by
  unfold fixedRowMoment
  refine Finset.sum_pos' (fun σ _ => mul_nonneg (σ.probability_pos W).le (Real.exp_nonneg _)) ?_
  let σ : Configuration (n + 1) := ⟨Edges.staircase _, Edges.staircase_domainWall _⟩
  exact ⟨σ, Finset.mem_univ _, mul_pos (σ.probability_pos W) (Real.exp_pos _)⟩

theorem upperTailProbability_nonneg {n : ℕ} (W : Weights) (r : Fin (n + 1)) (u : ℝ) :
    0 ≤ upperTailProbability W r u := by
  classical
  unfold upperTailProbability
  exact Finset.sum_nonneg fun σ _ => by
    split_ifs
    · exact (σ.probability_pos W).le
    · exact le_rfl

theorem fixedRowMoment_le_jointRowTransform {n : ℕ} (W : Weights) (r : Fin (n + 1)) (k h : ℝ) :
    fixedRowMoment W r k ≤ Real.exp (-h * (r.val : ℝ)) * jointRowTransform W n k h := by
  unfold fixedRowMoment jointRowTransform
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (σ.probability_pos W).le
  have hTerm : Real.exp (k * (exitPosition σ r : ℝ)) = Real.exp (-h * (r.val : ℝ)) *
      Real.exp (k * (exitPosition σ r : ℝ) + h * (r.val : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hTerm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact Finset.single_le_sum
    (f := fun s : Fin (n + 1) => Real.exp (k * (exitPosition σ s : ℝ) + h * (s.val : ℝ)))
    (fun s _ => Real.exp_nonneg _) (Finset.mem_univ r)

theorem exp_mul_upperTailProbability_le_fixedRowMoment {n : ℕ} (W : Weights)
    (r : Fin (n + 1)) {k : ℝ} (hk : 0 ≤ k) (u : ℝ) :
    Real.exp (k * u) * upperTailProbability W r u ≤ fixedRowMoment W r k := by
  classical
  unfold fixedRowMoment upperTailProbability
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  split_ifs with h
  · rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hk))
      (σ.probability_pos W).le
  · rw [mul_zero]
    exact mul_nonneg (σ.probability_pos W).le (Real.exp_nonneg _)

/-- The fixed-row exponential-moment limit in Corollary 4.3. -/
theorem tendsto_fixedRowLogMoment (P : Parameters) {y k : ℝ} (hY : y ∈ arcticHeightRange P) (hk : 0 < k)
    (r : (n : ℕ) → Fin (n + 1))
    (hy : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => fixedRowLogMoment P.weights (r n) k) atTop (𝓝 (fixedRowRate P y k)) := by
  obtain ⟨x, ⟨hx, hGap⟩, _⟩ := existsUnique_abscissa_tangentTiltGap P hY hk
  have hz : (x, y) ∈ largeDeviationDomain P := ⟨hY, hx.1, hx.2⟩
  let p := jointTangentParameters P (x, y)
  have hp : p ∈ sampledRowTransformDomain := jointTangentParameters_mapsTo P hz
  have hpk : p.1 = k := hGap
  have hI : arcticRate P (x, y) = k * x - fixedRowRate P y k :=
    arcticRate_eq_gap_mul_sub_fixedRowRate P hz hGap
  have hJ : jointRowRateForRegime P p.1 p.2 - p.2 * y = fixedRowRate P y k := by
    have h := arcticRate_eq_legendre P hz
    change arcticRate P (x, y) = x * p.1 + y * p.2 - jointRowRateForRegime P p.1 p.2 at h
    rw [hI, hpk] at h
    rw [hpk]
    linarith only [h, mul_comm x k, mul_comm y p.2]
  have hy0 := hy.sub tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [sub_zero, ← sub_div, add_sub_cancel_right] at hy0
  have hR := ((tendsto_jointRowLogMoment P hp).add tendsto_log_add_div_nat).sub (hy0.const_mul p.2)
  rw [add_zero, hJ] at hR
  have hu (n : ℕ) : fixedRowLogMoment P.weights (r n) k ≤
      jointRowLogMoment P.weights n p.1 p.2 + Real.log (n + 1 : ℝ) / (n + 1 : ℝ) -
        p.2 * ((r n).val / (n + 1 : ℝ)) := by
    let N : ℝ := n + 1
    have hN : 0 < N := by dsimp [N]; positivity
    have hZ := jointRowTransform_pos P.weights n p.1 p.2
    have hUp : fixedRowMoment P.weights (r n) k ≤
        Real.exp (-p.2 * ((r n).val : ℝ)) * jointRowTransform P.weights n p.1 p.2 := by
      calc
        _ = fixedRowMoment P.weights (r n) p.1 := by rw [hpk]
        _ ≤ _ := fixedRowMoment_le_jointRowTransform P.weights (r n) p.1 p.2
    have hLog := Real.log_le_log (fixedRowMoment_pos P.weights (r n) k) hUp
    rw [Real.log_mul (Real.exp_ne_zero _) hZ.ne', Real.log_exp] at hLog
    have hEq : Real.log (jointRowTransform P.weights n p.1 p.2) =
        N * jointRowLogMoment P.weights n p.1 p.2 + Real.log N := by
      dsimp only [jointRowLogMoment, N]
      rw [Real.log_div hZ.ne' hN.ne', ← mul_div_assoc, mul_div_cancel_left₀ _ hN.ne']
      ring
    rw [hEq] at hLog
    change Real.log (fixedRowMoment P.weights (r n) k) / N ≤ _
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ _ := hLog
      _ = _ := by
        change _ = (jointRowLogMoment P.weights n p.1 p.2 + Real.log N / N - p.2 * ((r n).val / N)) * N
        field_simp [hN.ne']
        ring
  let u (n : ℕ) := x * (n + 1 : ℝ)
  have hx0 : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 x) := by
    have hU (n : ℕ) : u n / (n + 1 : ℝ) = x := mul_div_cancel_right₀ _ (by positivity)
    simpa only [hU] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  have hT := tendsto_fixedRowLogTail_arcticRate P hz r u hx0 hy
  have hTPos : ∀ᶠ n in atTop, 0 < upperTailProbability P.weights (r n) (u n) := by
    filter_upwards [hT.eventually_lt_const (neg_neg_of_pos (arcticRate_pos P hz))] with n hn
    refine lt_of_le_of_ne (upperTailProbability_nonneg P.weights (r n) (u n)) ?_
    intro he
    simp [fixedRowLogTail, ← he] at hn
  have hl : ∀ᶠ n in atTop, k * x + fixedRowLogTail P (r n) (u n) ≤ fixedRowLogMoment P.weights (r n) k := by
    filter_upwards [hTPos] with n hn
    let N : ℝ := n + 1
    have hN : 0 < N := by dsimp [N]; positivity
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) hn)
      (exp_mul_upperTailProbability_le_fixedRowMoment P.weights (r n) hk.le (u n))
    rw [Real.log_mul (Real.exp_ne_zero _) hn.ne', Real.log_exp] at h
    change k * x + Real.log (upperTailProbability P.weights (r n) (u n)) / N ≤
      Real.log (fixedRowMoment P.weights (r n) k) / N
    apply (le_div_iff₀ hN).mpr
    change k * (x * N) + Real.log (upperTailProbability P.weights (r n) (u n)) ≤ _ at h
    convert h using 1
    field_simp
  have hL := hT.const_add (k * x)
  rw [hI] at hL
  have hEnd : k * x + -(k * x - fixedRowRate P y k) = fixedRowRate P y k := by ring
  rw [hEnd] at hL
  exact hL.squeeze' hR hl (Eventually.of_forall hu)

end

end SixVertexJams.Probe
