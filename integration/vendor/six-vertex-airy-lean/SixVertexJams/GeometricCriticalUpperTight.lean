import SixVertexJams.GeometricExitLocalization
import SixVertexJams.GeometricRainsLimitTransfer

/-! # Upper tightness for the critical and exponentially tilted laws -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory Finset
open scoped ENNReal Topology

noncomputable section

theorem geometricMean_zero_eq_boundary (q : ℝ) : geometricMean q 0 = geometricBoundaryMean q := by
  simp only [geometricMean, geometricBoundaryMean, Real.exp_zero, mul_one]

def criticalBoundaryHeightParam (q r : ℝ) (N : ℕ) : ℝ :=
  q * Real.exp (rainsCriticalTilt q r N)

private def criticalBoundaryCompanion (q r : ℝ) (n : ℕ) : ℝ :=
  -Real.log q - rainsCriticalTilt q r (n+1)

private theorem exp_criticalBoundaryCompanion {q : ℝ} (hq : 0 < q) (r : ℝ) (n : ℕ) :
    Real.exp (-criticalBoundaryCompanion q r n) = criticalBoundaryHeightParam q r (n+1) := by
  unfold criticalBoundaryCompanion criticalBoundaryHeightParam
  rw [show -(-Real.log q - rainsCriticalTilt q r (n+1)) =
    Real.log q + rainsCriticalTilt q r (n+1) by ring, Real.exp_add, Real.exp_log hq]

private theorem tendsto_criticalBoundaryCompanion (q r : ℝ) :
    Tendsto (criticalBoundaryCompanion q r) atTop (𝓝 (-Real.log q)) := by
  unfold criticalBoundaryCompanion
  simpa only [sub_zero] using ((rainsCriticalTilt_tendsto_zero q r).comp (tendsto_add_atTop_nat 1)).const_sub (-Real.log q)

private theorem exists_eventually_critical_boundary_drift_bound {q : ℝ} (hq : 0 < q)
    (hq₁ : q < 1) (r : ℝ) :
    ∃ D : ℝ, ∀ᶠ n in atTop,
      |geometricBoundaryMean (criticalBoundaryHeightParam q r (n+1)) - geometricMean q 0| *
        exitFluctuationUnit n ≤ D := by
  let H := 2 * geometricHorizontalScale q / geometricCubicScale q
  have hH : 0 < H :=
    div_pos (mul_pos (by norm_num) (geometricHorizontalScale_pos hq hq₁))
      (geometricCubicScale_pos hq hq₁)
  have hS : Tendsto (fun n : ℕ => (geometricBoundaryMean (criticalBoundaryHeightParam q r (n+1)) -
      geometricMean q 0) * H * exitFluctuationUnit n) atTop (𝓝 (2*r)) := by
    simpa only [H, exitFluctuationUnit, geometricMean_zero_eq_boundary, criticalBoundaryHeightParam,
      rainsCriticalTilt, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_geometricBoundaryDrift hq hq₁ r).comp (tendsto_add_atTop_nat 1)
  have hA := ((continuous_abs.continuousAt.tendsto.comp hS).div_const H)
  refine ⟨|2*r|/H+1, ?_⟩
  have hE := hA.eventually (Iio_mem_nhds (lt_add_one (|2*r|/H)))
  filter_upwards [hE] with n hn
  change |(geometricBoundaryMean (criticalBoundaryHeightParam q r (n+1)) - geometricMean q 0) *
    H * exitFluctuationUnit n| / H < _ at hn
  rw [abs_mul, abs_mul, abs_of_pos hH, abs_of_pos
    (zero_lt_one.trans_le (exitFluctuationUnit_one_le n)), mul_right_comm,
    mul_div_cancel_right₀ _ hH.ne'] at hn
  exact hn.le

/-- The finite Rains law corresponds to the drift pair (-r,0), and its
exponential tilt to (0,r). Both obey the same type of exit envelope. -/
theorem eventually_criticalRectangle_exitEnvelope_le (W : Weights) (hW : W.c = W.b)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (r₁ r₂ A : ℝ)
    (hLow : ∀ᶠ n in atTop, lowerContinuation q n (exitBlockWidth n)
      (A * exitFluctuationUnit n) (1/2)) :
    ∃ b c C U : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ n in atTop, ∀ M : ℝ, 1 ≤ M →
        rectangleLaw (n+1) (n+1) (ENNReal.ofReal (criticalBoundaryHeightParam q r₁ (n+1)))
          (ENNReal.ofReal (criticalBoundaryHeightParam q r₂ (n+1)))
          (ENNReal.ofReal q * ENNReal.ofReal q)
          (rectangleExitEnvelopeEvent q n b (2*M+U)) ≤ ENNReal.ofReal (C*Real.exp (-c*M)) := by
  let l := -Real.log q
  let K := Icc (l / 2) (2*l)
  have hl : 0 < l := neg_pos.mpr (Real.log_neg hq hq₁)
  have hK : IsCompact K := isCompact_Icc
  have hKpos : K ⊆ Ioi 0 := fun _ hk => (half_pos hl).trans_le hk.1
  have hLim : K ∈ 𝓝 l := Icc_mem_nhds (by linarith) (by linarith)
  have hLams : ∀ᶠ n in atTop, criticalBoundaryCompanion q r₁ n ∈ K ∧
      criticalBoundaryCompanion q r₂ n ∈ K :=
    ((tendsto_criticalBoundaryCompanion q r₁).eventually hLim).and
      ((tendsto_criticalBoundaryCompanion q r₂).eventually hLim)
  obtain ⟨D1, hD1⟩ := exists_eventually_critical_boundary_drift_bound hq hq₁ r₁
  obtain ⟨D2, hD2⟩ := exists_eventually_critical_boundary_drift_bound hq hq₁ r₂
  let D := max D1 D2
  have hd : ∀ᶠ n in atTop, ∀ lam ∈ ({criticalBoundaryCompanion q r₁ n,
      criticalBoundaryCompanion q r₂ n} : Set ℝ),
      |geometricBoundaryMean (Real.exp (-lam)) - geometricMean q 0| * exitFluctuationUnit n ≤ D := by
    filter_upwards [hD1,hD2] with n h1 h2
    intro lam hLam
    simp only [mem_insert_iff, mem_singleton_iff] at hLam
    rcases hLam with h | h
    · rw [h, exp_criticalBoundaryCompanion hq]
      exact h1.trans (le_max_left _ _)
    · rw [h, exp_criticalBoundaryCompanion hq]
      exact h2.trans (le_max_right _ _)
  simpa only [exp_criticalBoundaryCompanion hq] using
    eventually_rectangleExitEnvelope_le W hW hq hq₁ hK hKpos
      (criticalBoundaryCompanion q r₁) (criticalBoundaryCompanion q r₂) D A hLams hd hLow

theorem exists_scaledRectangleExitScore_eq_height {n : ℕ} (q : ℝ) (x : Rectangle (n+1) (n+1)) :
    ∃ s : AxisEntrance n n, scaledRectangleExitScore q x s =
      ((lastPassage (n+1) (n+1) x : ℝ) - (n+1:ℝ)*geometricDiagonalSpeed q) /
        exitFluctuationUnit n := by
  let f := reflectedEntranceScore (gridBoundary x.1) (gridBoundary x.2.1) (gridWeight x.2.2) n n
  have hNonempty : (Finset.univ : Finset (AxisEntrance n n)).Nonempty := ⟨Sum.inl 0, Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := exists_mem_eq_sup _ hNonempty f
  refine ⟨s, ?_⟩
  rw [lastPassage_eq_sup_reflectedEntranceScore]
  change ((f s : ℝ) - _) / _ = ((Finset.univ.sup f : ℕ) - _) / _
  rw [hs]
  unfold geometricDiagonalSpeed
  rw [geometricMean, Real.exp_zero, mul_one]
  congr 1
  ring

theorem lastPassage_right_exceedance_subset_exitEnvelope {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (M : ℝ) :
    {x | M / geometricCubicScale q < centeredDiagonalHeight q (n+1)
      (lastPassage (n+1) (n+1) x)} ⊆ rectangleExitEnvelopeEvent q n b M := by
  intro x hx
  obtain ⟨s, hs⟩ := exists_scaledRectangleExitScore_eq_height q x
  refine ⟨s, ?_⟩
  apply lt_of_lt_of_le (show M < scaledRectangleExitScore q x s from ?_)
    (le_add_of_nonneg_right (mul_nonneg hb (sq_nonneg _)))
  have H := geometricCubicScale_pos hq hq₁
  rw [hs]
  change M / geometricCubicScale q < _ at hx
  rw [centeredDiagonalHeight, diagonalReciprocalScale, Real.rpow_neg (Nat.cast_nonneg _)] at hx
  have he : ((n+1:ℕ):ℝ) ^ (1/3:ℝ) = exitFluctuationUnit n := by
    simp only [exitFluctuationUnit, Nat.cast_add, Nat.cast_one]
  rw [he] at hx
  have hEq (u : ℝ) : (exitFluctuationUnit n)⁻¹ / geometricCubicScale q * u =
      (u / exitFluctuationUnit n) / geometricCubicScale q := by ring
  rw [hEq] at hx
  exact (div_lt_div_iff_of_pos_right H).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hx)

/-- Upper tightness after either critical drift is a consequence of the
fresh near-diagonal lower-tail estimate. This gives the tightness input
of the exact geometric Rains moment transfer. -/
theorem criticalDiagonalHeightMeasure_upper_tight (W : Weights) (hW : W.c = W.b)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (r₁ r₂ A : ℝ)
    (hLow : ∀ᶠ n in atTop, lowerContinuation q n (exitBlockWidth n)
      (A * exitFluctuationUnit n) (1/2)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop,
      diagonalHeightMeasure q N (criticalBoundaryHeightParam q r₁ N)
        (criticalBoundaryHeightParam q r₂ N) (Ioi R) ≤ ε := by
  obtain ⟨b, c, C, U, hb, hc, hC, hE⟩ := eventually_criticalRectangle_exitEnvelope_le W hW hq hq₁ r₁ r₂ A hLow
  intro ε hε
  have hExp : Tendsto (fun M : ℝ => ENNReal.ofReal (C * Real.exp (-c*M))) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).mpr tendsto_id)
    simpa only [ENNReal.ofReal_zero, mul_zero, Function.comp_apply] using ENNReal.tendsto_ofReal (ht.const_mul C)
  obtain ⟨M, hM, hεM⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hExp.eventually (Iio_mem_nhds hε))).exists
  refine ⟨(2*M+U) / geometricCubicScale q, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hE
  filter_upwards [eventually_ge_atTop (N₀+1)] with N hN
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n+1 := ⟨N-1, by omega⟩
  have h := hN₀ n (by omega) M hM
  rw [diagonalHeightMeasure, Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
  refine (measure_mono (lastPassage_right_exceedance_subset_exitEnvelope hq hq₁ n b hb.le (2*M+U))).trans
    (h.trans hεM.le)

@[simp] theorem criticalBoundaryHeightParam_zero (q : ℝ) (N : ℕ) :
    criticalBoundaryHeightParam q 0 N = q := by
  simp only [criticalBoundaryHeightParam, rainsCriticalTilt, zero_div, zero_mul, Real.exp_zero, mul_one]

theorem criticalBoundaryHeightParam_neg (q r : ℝ) (N : ℕ) :
    criticalBoundaryHeightParam q (-r) N = q * Real.exp (-rainsCriticalTilt q r N) := by
  simp only [criticalBoundaryHeightParam, rainsCriticalTilt, neg_div, neg_mul]

/-- The size-biased Rains law has uniformly small upper tails. -/
theorem rainsTiltedHeightMeasure_upper_tight (W : Weights) (hW : W.c = W.b)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (r A : ℝ)
    (hLow : ∀ᶠ n in atTop, lowerContinuation q n (exitBlockWidth n)
      (A * exitFluctuationUnit n) (1/2)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop,
      diagonalHeightMeasure q N q (q * Real.exp (rainsCriticalTilt q r N)) (Ioi R) ≤ ε := by
  change ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop,
    diagonalHeightMeasure q N q (criticalBoundaryHeightParam q r N) (Ioi R) ≤ ε
  simpa only [criticalBoundaryHeightParam_zero] using
    criticalDiagonalHeightMeasure_upper_tight W hW hq hq₁ 0 r A hLow

end

end SixVertexJams.GeometricLPP
