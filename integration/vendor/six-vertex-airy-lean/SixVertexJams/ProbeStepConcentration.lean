import AHMeasureCompat
import SixVertexJams.RowWalk
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Exponential moments of the probe increments
-/

open Set MeasureTheory ProbabilityTheory

namespace SixVertexJams.Probe

noncomputable section

/-- The exact centered exponential moment of a probe increment, in terms of
the row free energy. -/
def stepCenteredLogMGF (W : Weights) (lam z : ℝ) : ℝ :=
  rowFreeEnergy W (lam - z) - rowFreeEnergy W lam - z * stepMean W lam

theorem hasSum_stepMass_mul_exp (W : Weights) {lam z : ℝ} (hLam : 0 < lam) (hZ : 0 < lam - z) :
    HasSum (fun d : ℕ => stepMass W lam d * Real.exp (z * d))
      (stepNormalizer W (lam - z) / stepNormalizer W lam) := by
  have h := (hasSum_stepMass W hZ).mul_right (stepNormalizer W (lam - z) / stepNormalizer W lam)
  simp only [one_mul] at h
  refine h.congr_fun fun d => ?_
  symm
  change (if d = 0 then 1 else (W.c / W.b) ^ 2) * Real.exp (-(lam - z) * d) /
      stepNormalizer W (lam - z) * (stepNormalizer W (lam - z) / stepNormalizer W lam) =
    (if d = 0 then 1 else (W.c / W.b) ^ 2) * Real.exp (-lam * d) / stepNormalizer W lam *
      Real.exp (z * d)
  rw [show -(lam - z) * (d : ℝ) = -lam * d + z * d by ring, Real.exp_add]
  field_simp [(stepNormalizer_pos W hLam).ne', (stepNormalizer_pos W hZ).ne']

theorem hasSum_stepMass_mul_centeredExp (W : Weights) {lam z : ℝ}
    (hLam : 0 < lam) (hZ : 0 < lam - z) :
    HasSum (fun d : ℕ => stepMass W lam d * Real.exp (z * ((d : ℝ) - stepMean W lam)))
      (Real.exp (stepCenteredLogMGF W lam z)) := by
  unfold stepCenteredLogMGF rowFreeEnergy
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (stepNormalizer_pos W hZ),
    Real.exp_log (stepNormalizer_pos W hLam), div_eq_mul_inv, ← Real.exp_neg]
  refine ((hasSum_stepMass_mul_exp W hLam hZ).mul_right _).congr_fun fun d => ?_
  rw [mul_sub, Real.exp_sub, Real.exp_neg, div_eq_mul_inv, mul_assoc]

private theorem hasDerivAt_stepCenteredLogMGF (W : Weights) {lam z : ℝ} (hZ : 0 < lam - z) :
    HasDerivAt (stepCenteredLogMGF W lam) (stepMean W (lam - z) - stepMean W lam) z := by
  have h := (hasDerivAt_rowFreeEnergy W hZ).comp z ((hasDerivAt_id' z).const_sub lam)
  unfold stepCenteredLogMGF
  convert (h.sub_const (rowFreeEnergy W lam)).sub ((hasDerivAt_id' z).mul_const (stepMean W lam)) using 1
  · rfl
  · ring

/-- Quadratic control of the centered log-MGF of the explicit probe increment,
uniform for all tilt parameters in a compact positive interval. -/
theorem exists_stepCenteredLogMGF_bound (W : Weights) {a b : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ lam ∈ Icc a b, ∀ z : ℝ, |z| ≤ a / 2 →
      |stepCenteredLogMGF W lam z| ≤ C * z ^ 2 := by
  let J := Icc (a / 2) (b + a / 2)
  let v := rowVariance ((W.c / W.b) ^ 2)
  have hPos {x : ℝ} (hx : x ∈ J) : 0 < x := (half_pos ha).trans_le hx.1
  have hCont : ContinuousOn (fun x => ‖v x‖) J := by
    apply ContinuousOn.norm
    intro x hx
    exact (differentiableAt_rowVariance (pow_pos (div_pos W.c_pos W.b_pos) 2) (hPos hx)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hCont
  let C := |M| + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hVC : ∀ x ∈ J, ‖-v x‖ ≤ C := by
    intro x hx
    rw [norm_neg]
    exact (hM (mem_image_of_mem _ hx)).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨C, hC, ?_⟩
  intro lam hLam z hz
  have hIn (t : ℝ) (ht : |t| ≤ a / 2) : lam - t ∈ J := by
    have htm := abs_le.mp ht
    exact ⟨by linarith [hLam.1, htm.2], by linarith [hLam.2, htm.1]⟩
  have hLamJ : lam ∈ J := by simpa using hIn 0 (by simpa only [abs_zero] using (half_pos ha).le)
  have hMeanBound (t : ℝ) (ht : |t| ≤ a / 2) :
      ‖stepMean W (lam - t) - stepMean W lam‖ ≤ C * |t| := by
    have h := (convex_Icc (a / 2) (b + a / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hasDerivAt_stepMean W (hPos hx)).hasDerivWithinAt) hVC hLamJ (hIn t ht)
    simpa [Real.norm_eq_abs, abs_neg] using h
  have hBetween (t : ℝ) (ht : t ∈ uIcc 0 z) : |t| ≤ |z| := by
    have hb := abs_le.mp (le_rfl : |z| ≤ |z|)
    have ht' : min 0 z ≤ t ∧ t ≤ max 0 z := ht
    rw [abs_le]
    exact ⟨(le_min (by simp) hb.1).trans ht'.1,
      ht'.2.trans (max_le (abs_nonneg _) hb.2)⟩
  have h := (convex_uIcc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hasDerivAt_stepCenteredLogMGF W (hPos (hIn t ((hBetween t ht).trans hz)))).hasDerivWithinAt)
    (fun t ht => (hMeanBound t ((hBetween t ht).trans hz)).trans
      (mul_le_mul_of_nonneg_left (hBetween t ht) hC.le)) left_mem_uIcc right_mem_uIcc
  simpa [stepCenteredLogMGF, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] using h

theorem exists_stepCenteredLogMGF_bound_compact (W : Weights) {Theta : Set ℝ}
    (hTheta : IsCompact Theta) (hPos : Theta ⊆ Ioi 0) :
    ∃ C > 0, ∃ z0 > 0, ∀ lam ∈ Theta, ∀ z : ℝ, |z| ≤ z0 →
      0 < lam - z ∧ |stepCenteredLogMGF W lam z| ≤ C * z ^ 2 := by
  by_cases hn : Theta.Nonempty
  · obtain ⟨a, hA⟩ := hTheta.exists_isLeast hn
    obtain ⟨b, hB⟩ := hTheta.exists_isGreatest hn
    have ha : 0 < a := hPos hA.1
    obtain ⟨C, hC, h⟩ := exists_stepCenteredLogMGF_bound W (b := b) ha
    refine ⟨C, hC, a / 2, half_pos ha, fun lam hlam z hz => ⟨?_, h lam ⟨hA.2 hlam, hB.2 hlam⟩ z hz⟩⟩
    have hz' := (le_abs_self z).trans hz
    linarith [hA.2 hlam]
  · exact ⟨1, one_pos, 1, one_pos, fun _ h => (hn ⟨_, h⟩).elim⟩

/-- The uncapped increment law in (2.3). -/
def stepPMF (W : Weights) {lam : ℝ} (hLam : 0 < lam) : PMF ℕ :=
  ⟨fun d => ENNReal.ofReal (stepMass W lam d), ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => (stepMass_pos W hLam d).le)
      (hasSum_stepMass W hLam).summable, (hasSum_stepMass W hLam).tsum_eq, ENNReal.ofReal_one])⟩

@[simp] theorem stepPMF_apply (W : Weights) {lam : ℝ} (hLam : 0 < lam) (d : ℕ) :
    stepPMF W hLam d = ENNReal.ofReal (stepMass W lam d) := rfl

theorem integrable_centeredExp_stepPMF (W : Weights) {lam z : ℝ}
    (hLam : 0 < lam) (hZ : 0 < lam - z) :
    Integrable (fun d : ℕ => Real.exp (z * ((d : ℝ) - stepMean W lam))) (stepPMF W hLam).toMeasure := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
  have hSum := hasSum_stepMass_mul_centeredExp W hLam hZ
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply,
    Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), mul_comm (ENNReal.ofReal (Real.exp _)),
    ← ENNReal.ofReal_mul (stepMass_pos W hLam _).le]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => mul_nonneg (stepMass_pos W hLam d).le (Real.exp_pos _).le)
    hSum.summable, hSum.tsum_eq]
  exact ENNReal.ofReal_lt_top

theorem mgf_centered_stepPMF (W : Weights) {lam z : ℝ}
    (hLam : 0 < lam) (hZ : 0 < lam - z) :
    mgf (fun d : ℕ => (d : ℝ) - stepMean W lam) (stepPMF W hLam).toMeasure z =
      Real.exp (stepCenteredLogMGF W lam z) := by
  rw [mgf, PMF.integral_eq_tsum _ _ (integrable_centeredExp_stepPMF W hLam hZ)]
  simp only [stepPMF_apply, ENNReal.toReal_ofReal (stepMass_pos W hLam _).le, smul_eq_mul]
  exact (hasSum_stepMass_mul_centeredExp W hLam hZ).tsum_eq

end

end SixVertexJams.Probe
