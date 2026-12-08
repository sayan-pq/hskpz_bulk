import SixVertexJams.ProbeCharacteristicBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The uniform quadratic expansion of the centered characteristic function
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- The characteristic function of the probe increment centered by its mean. -/
def centeredStepCharacteristic (W : Weights) (lam t : ℝ) : ℂ :=
  stepCharacteristic W lam t * probeWave t (-stepMean W lam)

theorem centeredStepCharacteristic_eq_tsum (W : Weights) (lam t : ℝ) :
    centeredStepCharacteristic W lam t =
      ∑' d : ℕ, (stepMass W lam d : ℂ) * probeWave t ((d : ℝ) - stepMean W lam) := by
  rw [centeredStepCharacteristic, stepCharacteristic, ← tsum_mul_right]
  apply tsum_congr
  intro d
  rw [probeWave_sub, mul_assoc]

theorem norm_centeredStepCharacteristic (W : Weights) (lam t : ℝ) :
    ‖centeredStepCharacteristic W lam t‖ = ‖stepCharacteristic W lam t‖ := by
  rw [centeredStepCharacteristic, norm_mul, norm_probeWave, mul_one]

theorem continuous_stepCharacteristic (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (stepCharacteristic W lam) := by
  unfold stepCharacteristic
  apply continuous_tsum (u := stepMass W lam)
  · intro d
    unfold probeWave
    fun_prop
  · exact (hasSum_stepMass W hlam).summable
  · intro d t
    simp only [norm_mul, norm_probeWave, mul_one, Complex.norm_real, Real.norm_of_nonneg (stepMass_pos W hlam d).le, le_refl]

theorem continuous_centeredStepCharacteristic (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (centeredStepCharacteristic W lam) := by
  unfold centeredStepCharacteristic
  apply (continuous_stepCharacteristic W hlam).mul
  unfold probeWave
  fun_prop

private theorem pure_imaginary_exp_cubic_bound (z : ℂ) (hz : z.re = 0) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ (4 + Real.exp 1) * ‖z‖ ^ 3 := by
  by_cases h : ‖z‖ ≤ 1
  · have hExp := Real.exp_le_exp.mpr h
    have hB := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
    have hS : (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) = 1 + z + z ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hS] at hB
    refine hB.trans ((mul_le_mul_of_nonneg_left hExp (pow_nonneg (norm_nonneg z) 3)).trans ?_)
    rw [mul_comm (‖z‖ ^ 3)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (pow_nonneg (norm_nonneg z) 3)
  · have hz1 : 1 ≤ ‖z‖ := (lt_of_not_ge h).le
    have hExp : ‖Complex.exp z‖ = 1 := by rw [Complex.norm_exp, hz, Real.exp_zero]
    have hQuad : ‖z ^ 2 / (2 : ℂ)‖ = ‖z‖ ^ 2 / 2 := by
      rw [norm_div, norm_pow]
      norm_num
    have hN := norm_sub_le (Complex.exp z) (1 + z + z ^ 2 / 2)
    have hAdd := norm_add_le (1 + z) (z ^ 2 / 2)
    have hAdd' := norm_add_le (1 : ℂ) z
    rw [norm_one] at hAdd'
    rw [hExp] at hN
    rw [hQuad] at hAdd
    have hSq : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz1
    have hCub : 1 ≤ ‖z‖ ^ 3 := one_le_pow₀ hz1
    have hzCub : ‖z‖ ≤ ‖z‖ ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hSq (norm_nonneg z)]
    have hSqCub : ‖z‖ ^ 2 ≤ ‖z‖ ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hz1 (sq_nonneg ‖z‖)]
    nlinarith only [hN, hAdd, hAdd', hCub, hzCub, hSqCub,
      mul_nonneg (Real.exp_pos 1).le (pow_nonneg (norm_nonneg z) 3)]

private theorem exists_uniform_centeredThirdMoment (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) : ∃ M > 0, ∀ lam ∈ K,
      Summable (fun d : ℕ => stepMass W lam d * |(d : ℝ) - stepMean W lam| ^ 3) ∧
      (∑' d : ℕ, stepMass W lam d * |(d : ℝ) - stepMean W lam| ^ 3) ≤ M := by
  by_cases hNE : K.Nonempty
  · obtain ⟨a, ha⟩ := hK.exists_isLeast hNE
    have ha0 : 0 < a := hPos ha.1
    have hVc : ContinuousOn (stepMean W) K := fun l hl =>
      (hasDerivAt_stepMean W (hPos hl)).continuousAt.continuousWithinAt
    obtain ⟨m, hm⟩ := hK.bddAbove_image hVc
    let V := |m| + 1
    have hV : 0 < V := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    let Q := max 1 ((W.c / W.b) ^ (2 : ℕ))
    have hQ : 0 < Q := zero_lt_one.trans_le (le_max_left _ _)
    let r := Real.exp (-a)
    have hr0 : 0 < r := Real.exp_pos _
    have hr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha0)
    let B (d : ℕ) := 4 * Q * (((d : ℝ) ^ 3) * r ^ d + V ^ 3 * r ^ d)
    have hB : Summable B :=
      ((summable_pow_mul_geometric_of_norm_lt_one 3 hr).add
        ((summable_geometric_of_norm_lt_one hr).mul_left (V ^ 3))).mul_left (4 * Q)
    let M := |∑' d : ℕ, B d| + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    refine ⟨M, hM, ?_⟩
    intro l hl
    have hl0 := hPos hl
    have hV' : stepMean W l ≤ V := (hm (mem_image_of_mem _ hl)).trans ((le_abs_self m).trans (le_add_of_nonneg_right zero_le_one))
    have hv : 0 ≤ stepMean W l := (rowSlope_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hl0).le
    have hBd (d : ℕ) : stepMass W l d ≤ Q * r ^ d := by
      have hD : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
      have hExp : Real.exp (-l * (d : ℝ)) ≤ r ^ d := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hMul := mul_le_mul_of_nonneg_right (ha.2 hl) hD
        linarith only [hMul]
      have hQ' : (if d = 0 then (1 : ℝ) else (W.c / W.b) ^ 2) ≤ Q := by
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hQn : 0 ≤ (if d = 0 then (1 : ℝ) else (W.c / W.b) ^ 2) := by split_ifs <;> positivity
      change (if d = 0 then (1 : ℝ) else (W.c / W.b) ^ 2) * Real.exp (-l * (d : ℝ)) /
        stepNormalizer W l ≤ Q * r ^ d
      exact (div_le_self (mul_nonneg hQn (Real.exp_nonneg _)) (stepNormalizer_gt_one W hl0).le).trans
        (mul_le_mul hQ' hExp (Real.exp_nonneg _) hQ.le)
    let f (d : ℕ) := stepMass W l d * |(d : ℝ) - stepMean W l| ^ 3
    have hf0 (d : ℕ) : 0 ≤ f d := mul_nonneg (stepMass_pos W hl0 d).le (pow_nonneg (abs_nonneg _) _)
    have hf (d : ℕ) : f d ≤ B d := by
      have hAbs : |(d : ℝ) - stepMean W l| ≤ (d : ℝ) + V := abs_le.mpr ⟨by linarith, by linarith⟩
      have hCub : |(d : ℝ) - stepMean W l| ^ 3 ≤ 4 * ((d : ℝ) ^ 3 + V ^ 3) := by
        refine (pow_le_pow_left₀ (abs_nonneg _) hAbs 3).trans ?_
        nlinarith only [mul_nonneg (add_nonneg (Nat.cast_nonneg d) hV.le) (sq_nonneg ((d : ℝ) - V))]
      exact (mul_le_mul (hBd d) hCub (pow_nonneg (abs_nonneg _) _) (mul_nonneg hQ.le (pow_nonneg hr0.le _))).trans_eq
        (by unfold B; ring)
    have hfS : Summable f := hB.of_nonneg_of_le hf0 hf
    exact ⟨hfS, (hfS.tsum_le_tsum hf hB).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩
  · exact ⟨1, one_pos, fun l hl => (hNE ⟨l, hl⟩).elim⟩

/-- A third-order error bound for the centered characteristic function, uniformly on compact tilts. -/
theorem exists_centeredStepCharacteristic_error (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) :
    ∃ C > 0, ∀ lam ∈ K, ∀ t : ℝ,
      ‖centeredStepCharacteristic W lam t -
        (1 - (rowVariance ((W.c / W.b) ^ 2) lam : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤ C * |t| ^ 3 := by
  obtain ⟨M, hM, hThird⟩ := exists_uniform_centeredThirdMoment W hK hPos
  let C := (4 + Real.exp 1) * M
  refine ⟨C, mul_pos (by positivity) hM, ?_⟩
  intro lam hlam t
  have hl := hPos hlam
  let p := stepMass W lam
  let v := stepMean W lam
  let ν := rowVariance ((W.c / W.b) ^ 2) lam
  let z := (t : ℂ) * Complex.I
  let X (d : ℕ) := (d : ℝ) - v
  let f (d : ℕ) := (p d : ℂ) * Complex.exp (z * (X d : ℂ))
  let P (d : ℕ) := (p d : ℂ) * (1 + z * (X d : ℂ) + (z * (X d : ℂ)) ^ 2 / 2)
  have h0 : HasSum (fun d : ℕ => (p d : ℂ)) 1 := by
    simpa only [Complex.ofReal_one] using (Complex.hasSum_ofReal.mpr (hasSum_stepMass W hl))
  have h1r : HasSum (fun d : ℕ => p d * X d) 0 := by
    have h := (hasSum_stepMean W hl).sub ((hasSum_stepMass W hl).mul_left v)
    have h' : HasSum (fun d : ℕ => (d : ℝ) * p d - v * p d) (v - v * 1) := h
    rw [mul_one, sub_self] at h'
    refine h'.congr_fun fun d => ?_
    dsimp [X]
    ring
  have h1 : HasSum (fun d : ℕ => (p d : ℂ) * (X d : ℂ)) 0 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_zero] using (Complex.hasSum_ofReal.mpr h1r)
  have h2r : HasSum (fun d : ℕ => p d * (X d) ^ 2) ν := (hasSum_stepVariance W hl).congr_fun fun d => by
    dsimp [X]
    ring
  have h2 : HasSum (fun d : ℕ => (p d : ℂ) * (X d : ℂ) ^ 2) (ν : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using (Complex.hasSum_ofReal.mpr h2r)
  have hPS : HasSum P (1 - (ν : ℂ) * (t : ℂ) ^ 2 / 2) := by
    have h := (h0.add (h1.mul_left z)).add (h2.mul_left (z ^ 2 / 2))
    have hEq : 1 + z * 0 + (z ^ 2 / 2) * (ν : ℂ) = 1 - (ν : ℂ) * (t : ℂ) ^ 2 / 2 := by
      dsimp only [z]
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hEq] at h
    exact h.congr_fun fun d => by dsimp only [P]; ring
  have hFS : HasSum f (centeredStepCharacteristic W lam t) := by
    have hf : Summable f := (summable_norm_stepCharacteristic W hl t).of_norm.mul_right (probeWave t (-v)) |>.congr
      (fun d => by change (p d : ℂ) * probeWave t d * probeWave t (-v) = f d
                   rw [mul_assoc, ← probeWave_sub]; rfl)
    rw [centeredStepCharacteristic_eq_tsum]
    exact hf.hasSum
  let G (d : ℕ) := p d * |X d| ^ 3
  obtain ⟨hG, hGSum⟩ := hThird lam hlam
  have hg (d : ℕ) : ‖f d - P d‖ ≤ ((4 + Real.exp 1) * |t| ^ 3) * G d := by
    have hRe : (z * (X d : ℂ)).re = 0 := by simp [z, Complex.mul_re, Complex.mul_im]
    have hNz : ‖z * (X d : ℂ)‖ = |t| * |X d| := by
      simp [z, Complex.norm_real, Real.norm_eq_abs]
    have hB := pure_imaginary_exp_cubic_bound (z * (X d : ℂ)) hRe
    rw [hNz, mul_pow] at hB
    change ‖(p d : ℂ) * Complex.exp (z * (X d : ℂ)) - (p d : ℂ) * _‖ ≤ _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (stepMass_pos W hl d).le]
    have hBound := mul_le_mul_of_nonneg_left hB (stepMass_pos W hl d).le
    rw [mul_pow z] 
    refine hBound.trans_eq ?_
    dsimp only [G, p]
    ring
  have hSummable : Summable (fun d : ℕ => ‖f d - P d‖) :=
    (hG.mul_left ((4 + Real.exp 1) * |t| ^ 3)).of_nonneg_of_le (fun _ => norm_nonneg _) hg
  rw [← (hFS.sub hPS).tsum_eq]
  calc
    _ ≤ ∑' d : ℕ, ‖f d - P d‖ := norm_tsum_le_tsum_norm hSummable
    _ ≤ ∑' d : ℕ, ((4 + Real.exp 1) * |t| ^ 3) * G d :=
      hSummable.tsum_le_tsum hg (hG.mul_left _)
    _ ≤ C * |t| ^ 3 := by
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left hGSum (by positivity)).trans_eq (by unfold C; ring)

end

end SixVertexJams.Probe
