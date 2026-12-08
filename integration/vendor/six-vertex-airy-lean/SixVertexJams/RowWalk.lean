import SixVertexJams.Analysis
import SixVertexJams.Local
import Mathlib.Data.Nat.Choose.Cast

/-!
# Row free energy of the six-vertex weights

The normalizer for the row walk and the analytic phase use the same row free
energy at the ratio `q = (c / b)^2`.
-/

namespace SixVertexJams

theorem rowFreeEnergy_eq_rowEnergy (W : Weights) :
    rowFreeEnergy W = rowEnergy ((W.c / W.b) ^ 2) :=
  rfl

theorem stepMean_eq_rowSlope (W : Weights) :
    stepMean W = rowSlope ((W.c / W.b) ^ 2) :=
  rfl

theorem hasDerivAt_rowFreeEnergy (W : Weights) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (rowFreeEnergy W) (-stepMean W u) u :=
  hasDerivAt_rowEnergy (pow_pos (div_pos W.c_pos W.b_pos) 2) hu

theorem hasDerivAt_stepMean (W : Weights) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (stepMean W) (-rowVariance ((W.c / W.b) ^ 2) u) u :=
  hasDerivAt_rowSlope (pow_pos (div_pos W.c_pos W.b_pos) 2) hu

theorem deriv_deriv_rowFreeEnergy (W : Weights) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (rowFreeEnergy W)) u = rowVariance ((W.c / W.b) ^ 2) u :=
  deriv_deriv_rowEnergy (pow_pos (div_pos W.c_pos W.b_pos) 2) hu

noncomputable section

open scoped BigOperators

private theorem geometric_second_moment {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => (n : ℝ)^2 * r^n) (r * (1 + r) / (1 - r)^3) := by
  have hchooseTail :
      HasSum (fun n : ℕ => ((n + 2).choose 2 : ℝ) * r^(n + 2))
        (r^2 / (1 - r)^3) := by
    convert (hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_left (r^2) using 1
    · funext n
      rw [pow_add]
      ring
    · ring
  let f (n : ℕ) : ℝ := (n.choose 2 : ℝ) * r^n
  have hzero : f 0 = 0 := by simp [f]
  have hone : f 1 = 0 := by simp [f]
  have hsum : ∑ n ∈ Finset.range 2, f n = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hzero, hone, add_zero]
  have hchoose : HasSum f (r^2 / (1 - r)^3) := by
    simpa only [hsum, add_zero] using (hasSum_nat_add_iff (f := f) 2).mp hchooseTail
  have hfirst := hasSum_coe_mul_geometric_of_norm_lt_one hr
  convert (hchoose.mul_left 2).add hfirst using 1
  · funext n
    change (n : ℝ)^2 * r^n = 2 * ((n.choose 2 : ℝ) * r^n) + n * r^n
    rw [Nat.cast_choose_two]
    ring
  · have hne : 1 - r ≠ 0 := by
      intro hh
      have : r = 1 := by linarith
      simp [this] at hr
    field_simp [hne]
    ring

private theorem geometric_second_moment_weighted (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun d : ℕ => (d : ℝ)^2 * stepMass W lam d)
      ((W.c / W.b)^2 * Real.exp lam * (Real.exp lam + 1) /
        ((Real.exp lam - 1)^2 * (Real.exp lam - 1 + (W.c / W.b)^2))) := by
  let decay := Real.exp (-lam)
  let multiplier := (W.c / W.b)^2 / stepNormalizer W lam
  have hnorm : ‖decay‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-lam))]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hf : (fun d : ℕ => (d : ℝ)^2 * stepMass W lam d) =
      (fun d : ℕ => multiplier * ((d : ℝ)^2 * decay ^ d)) := by
    funext d
    cases d with
    | zero => simp
    | succ d =>
      have hmass : stepMass W lam (d + 1) =
          (W.c / W.b)^2 * Real.exp (-lam * ((d + 1 : ℕ) : ℝ)) / stepNormalizer W lam := by
        change ((if d + 1 = 0 then 1 else (W.c / W.b)^2) *
          Real.exp (-lam * ((d + 1 : ℕ) : ℝ))) / stepNormalizer W lam = _
        rw [if_neg (Nat.succ_ne_zero d)]
      rw [hmass, show -lam * ((d + 1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) * -lam by ring,
        Real.exp_nat_mul]
      dsimp only [multiplier, decay]
      ring
  have hd : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)
  have hadd : 0 < Real.exp lam - 1 + (W.c / W.b)^2 := add_pos_of_pos_of_nonneg hd (sq_nonneg _)
  have hZ :
      stepNormalizer W lam = (Real.exp lam - 1 + (W.c / W.b)^2) / (Real.exp lam - 1) := by
    unfold stepNormalizer
    field_simp [ne_of_gt hd]
  have hdecay : 1 - decay = (Real.exp lam - 1) / Real.exp lam := by
    dsimp only [decay]
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero lam]
  rw [hf]
  convert (geometric_second_moment hnorm).mul_left multiplier using 1
  rw [hdecay]
  unfold multiplier
  rw [hZ]
  dsimp only [decay]
  rw [Real.exp_neg]
  field_simp [ne_of_gt hd, ne_of_gt hadd, Real.exp_ne_zero lam]

/-- The free-step variance asserted in Section 2.1. -/
theorem hasSum_stepVariance (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun d : ℕ => ((d : ℝ) - stepMean W lam)^2 * stepMass W lam d)
      (rowVariance ((W.c / W.b)^2) lam) := by
  have h := ((geometric_second_moment_weighted W hlam).sub
    ((hasSum_stepMean W hlam).mul_left (2 * stepMean W lam))).add
    ((hasSum_stepMass W hlam).mul_left ((stepMean W lam)^2))
  convert h using 1
  · funext d
    ring
  · have hexp : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)
    have hadd : 0 < Real.exp lam - 1 + (W.c / W.b)^2 :=
      add_pos_of_pos_of_nonneg hexp (sq_nonneg _)
    unfold rowVariance stepMean
    field_simp [ne_of_gt W.b_pos, ne_of_gt hexp, ne_of_gt hadd, Real.exp_ne_zero lam]
    ring

/-- The second derivative of the row free energy is the variance of its
free step law. -/
theorem hasSum_stepVariance_deriv (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun d : ℕ => ((d : ℝ) - stepMean W lam)^2 * stepMass W lam d)
      (deriv (deriv (rowFreeEnergy W)) lam) := by
  rw [deriv_deriv_rowFreeEnergy W hlam]
  exact hasSum_stepVariance W hlam

end

end SixVertexJams
