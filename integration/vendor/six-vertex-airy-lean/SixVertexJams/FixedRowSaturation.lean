import SixVertexJams.FixedRowMoment
import SixVertexJams.TangentWallRate

/-!
# The saturation limits in Corollary 4.2
-/

namespace SixVertexJams.Probe

open Set Filter Spectral BoundaryTransform
open scoped Topology BigOperators

noncomputable section

theorem upperTailProbability_antitone {n : ℕ} (W : Weights) (r : Fin (n + 1)) :
    Antitone (upperTailProbability W r) := by
  classical
  intro a b hab
  unfold upperTailProbability
  apply Finset.sum_le_sum
  intro σ _
  split_ifs with hb ha ha
  · exact le_rfl
  · exact False.elim (ha (hab.trans hb))
  · exact (σ.probability_pos W).le
  · exact le_rfl

theorem upperTailProbability_le_one {n : ℕ} (W : Weights) (r : Fin (n + 1)) (a : ℝ) :
    upperTailProbability W r a ≤ 1 := by
  classical
  rw [← Configuration.sum_probability (n + 1) W]
  unfold upperTailProbability
  apply Finset.sum_le_sum
  intro σ _
  split_ifs
  · exact le_rfl
  · exact (σ.probability_pos W).le

private theorem eventually_upperTailProbability_pos_of_rate (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) (r : (n : ℕ) → Fin (n + 1)) (u : ℕ → ℝ)
    (hx : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 z.1))
    (hy : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 z.2)) :
    ∀ᶠ n in atTop, 0 < upperTailProbability P.weights (r n) (u n) := by
  have h := tendsto_fixedRowLogTail_arcticRate P hz r u hx hy
  filter_upwards [h.eventually_lt_const (neg_neg_of_pos (arcticRate_pos P hz))] with n hn
  refine lt_of_le_of_ne (upperTailProbability_nonneg P.weights (r n) (u n)) ?_
  intro he
  simp [fixedRowLogTail, ← he] at hn

/-- Below and at the arctic edge, the log-tail limit saturates at zero. -/
theorem tendsto_fixedRowLogTail_belowEdge (P : Parameters) {x y : ℝ}
    (hY : y ∈ arcticHeightRange P) (hX : x ≤ arcticGraph P y)
    (r : (n : ℕ) → Fin (n + 1)) (u : ℕ → ℝ)
    (hx : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => fixedRowLogTail P (r n) (u n)) atTop (𝓝 0) := by
  have hLower (a : ℝ) (ha : a < 0) :
      ∀ᶠ n in atTop, 0 < upperTailProbability P.weights (r n) (u n) ∧ a < fixedRowLogTail P (r n) (u n) := by
    have hEdge := (tendsto_arcticRate_edge P hY).neg
    rw [neg_zero] at hEdge
    obtain ⟨t, ht, htA⟩ := ((eventually_mem_largeDeviationDomain_edge P hY).and
      (hEdge.eventually_const_lt ha)).exists
    let z (n : ℕ) := t * (n + 1 : ℝ)
    have hZ : Tendsto (fun n => z n / (n + 1 : ℝ)) atTop (𝓝 t) := by
      have h (n : ℕ) : z n / (n + 1 : ℝ) = t := mul_div_cancel_right₀ _ (by positivity)
      simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t))
    have hxT : x < t := hX.trans_lt ht.2.1
    have hBound := (tendsto_fixedRowLogTail_arcticRate P ht r z hZ hy).eventually_const_lt htA
    have hPos := eventually_upperTailProbability_pos_of_rate P ht r z hZ hy
    filter_upwards [hx.eventually_lt_const hxT, hBound, hPos] with n hn hA hP
    have hZT : u n ≤ z n := ((div_lt_iff₀ (by positivity : 0 < (n + 1 : ℝ))).mp hn).le
    have hU := upperTailProbability_antitone P.weights (r n) hZT
    exact ⟨hP.trans_le hU, hA.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hP hU) (by positivity))⟩
  apply tendsto_order.mpr
  refine ⟨fun a ha => (hLower a ha).mono fun _ h => h.2, ?_⟩
  intro a ha
  filter_upwards [hLower (-1) (by norm_num)] with n hn
  have h := Real.log_le_log hn.1 (upperTailProbability_le_one P.weights (r n) (u n))
  rw [Real.log_one] at h
  exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans_lt ha

private theorem fixedRowMoment_bottom (W : Weights) (n : ℕ) (t : ℝ) :
    fixedRowMoment W (0 : Fin (n + 1)) t = boundaryMoment W n t := by
  unfold fixedRowMoment boundaryMoment
  apply Finset.sum_congr rfl
  intro σ _
  rw [← bottomExit_eq_exitPosition, Int.cast_natCast]

private theorem tendsto_normalizedBoundaryLogMoment_regime (P : Parameters) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => normalizedBoundaryLogMoment P.weights n t) atTop (𝓝 (boundaryFreeEnergyForRegime P t)) := by
  by_cases hr : P.regime = .antiferroelectric
  · simpa only [boundaryFreeEnergyForRegime, if_pos hr] using tendsto_af_boundaryFreeEnergy P hr ht
  · simpa only [boundaryFreeEnergyForRegime, if_neg hr] using tendsto_continuous_boundaryFreeEnergy P hr ht

private theorem secantMeanAtTilt_strictMonoOn (P : Parameters) : StrictMonoOn (secantMeanAtTilt P) (Ioi 0) := by
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ ht => (hasDerivAt_secantMeanAtTilt P ht).continuousAt.continuousWithinAt
  rw [isOpen_Ioi.interior_eq]
  intro t ht
  rw [(hasDerivAt_secantMeanAtTilt P ht).deriv]
  have h := arcticHeight_mul_variance (F₂ := secantMeanDerivativeAtTilt P) hq ht
  rw [← curveHeightAtTilt_eq_arcticHeight P ht] at h
  rw [← h]
  exact mul_pos (curveAtTilt_ranges P ht).1 (rowVariance_pos hq ht)

private theorem boundary_tail_tilt_lower {n : ℕ} (W : Weights) {t : ℝ} (ht : 0 ≤ t) (v b : ℝ)
    (A : Finset (Configuration (n + 1)))
    (hA : ∀ σ ∈ A, v ≤ (bottomExit σ : ℝ) ∧ (bottomExit σ : ℝ) ≤ b * (n + 1 : ℝ)) :
    Real.exp ((n + 1 : ℝ) * (normalizedBoundaryLogMoment W n t - t * b)) * tiltedMass W n t A ≤
      upperTailProbability W (0 : Fin (n + 1)) v := by
  classical
  let N : ℝ := n + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hZ := boundaryMoment_pos W n t
  have he : Real.exp (N * normalizedBoundaryLogMoment W n t) = boundaryMoment W n t := by
    rw [normalizedBoundaryLogMoment]
    change Real.exp (N * (Real.log (boundaryMoment W n t) / N)) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hN.ne', Real.exp_log hZ]
  unfold tiltedMass upperTailProbability
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ σ ∈ A, if v ≤ (exitPosition σ (0 : Fin (n + 1)) : ℝ) then σ.probability W else 0 := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [← bottomExit_eq_exitPosition, Int.cast_natCast, if_pos (hA σ hσ).1]
      unfold tiltedProbability
      rw [← mul_div_assoc, div_le_iff₀ hZ, mul_left_comm, ← Real.exp_add, ← he]
      apply mul_le_mul_of_nonneg_left _ (σ.probability_pos W).le
      apply Real.exp_le_exp.mpr
      change N * (normalizedBoundaryLogMoment W n t - t * b) + t * bottomExit σ ≤
        N * normalizedBoundaryLogMoment W n t
      have h := mul_le_mul_of_nonneg_left (hA σ hσ).2 ht
      linarith only [h, show N * (normalizedBoundaryLogMoment W n t - t * b) =
        N * normalizedBoundaryLogMoment W n t - t * (b * N) by ring]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun σ _ _ => by
      split_ifs
      · exact (σ.probability_pos W).le
      · exact le_rfl

private theorem eventually_bottomTail_lower (P : Parameters) {v a t : ℝ} (ht : 0 < t)
    (u : ℕ → ℝ) (hv : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 v))
    (hD : v < secantMeanAtTilt P t) (ha : a < boundaryFreeEnergyForRegime P t - t * secantMeanAtTilt P t) :
    ∀ᶠ n in atTop, 0 < upperTailProbability P.weights (0 : Fin (n + 1)) (u n) ∧
      a < fixedRowLogTail P (0 : Fin (n + 1)) (u n) := by
  classical
  let d := secantMeanAtTilt P t
  let F := boundaryFreeEnergyForRegime P
  let eps := min (d - v) ((F t - t * d - a) / t) / 2
  have heps : 0 < eps := div_pos (lt_min (sub_pos.mpr hD) (div_pos (sub_pos.mpr ha) ht)) (by norm_num)
  have hV : v < d - eps := by
    have h := min_le_left (d - v) ((F t - t * d - a) / t)
    dsimp only [eps]
    linarith
  have hA : a < F t - t * (d + eps) := by
    have h := min_le_right (d - v) ((F t - t * d - a) / t)
    have h' := (le_div_iff₀ ht).mp h
    have hpos : 0 < t * eps := mul_pos ht heps
    change min (d - v) ((F t - t * d - a) / t) * t ≤ F t - t * d - a at h'
    unfold eps at hpos ⊢
    nlinarith only [h', hpos]
  obtain ⟨c, hc, hC⟩ := tiltedMass_deviation_le_exponential P.weights ht
    (hasDerivAt_boundaryFreeEnergyForRegime P ht) heps (tendsto_normalizedBoundaryLogMoment_regime P)
  let W := P.weights
  let A (n : ℕ) : Finset (Configuration (n + 1)) :=
    Finset.univ.filter fun σ => |bottomExit σ / (n + 1 : ℝ) - d| < eps
  let B (n : ℕ) : Finset (Configuration (n + 1)) :=
    Finset.univ.filter fun σ => eps ≤ |bottomExit σ / (n + 1 : ℝ) - d|
  have hSum (n : ℕ) : tiltedMass W n t (A n) + tiltedMass W n t (B n) = 1 := by
    rw [tiltedMass, tiltedMass, ← Finset.sum_union]
    · have hU : A n ∪ B n = Finset.univ := by
        ext σ
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge _ _
      rw [hU, sum_tiltedProbability]
    · refine Finset.disjoint_left.mpr ?_
      intro σ hσ hσ'
      exact (Finset.mem_filter.mp hσ').2.not_gt (Finset.mem_filter.mp hσ).2
  have hExp : Tendsto (fun n : ℕ => 2 * Real.exp (-c * (n + 1 : ℝ))) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hN.const_mul_atTop hc)).const_mul 2
    simpa only [Function.comp_apply, neg_mul, mul_zero] using h
  have hSmall : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ tiltedMass W n t (A n) := by
    filter_upwards [hC, hExp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn he
    have hs := hSum n
    change tiltedMass W n t (B n) ≤ 2 * Real.exp (-c * (n + 1 : ℝ)) at hn
    linarith only [hs, hn, he]
  have hLogN : Tendsto (fun n : ℕ => Real.log (1 / 2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.log (1 / 2 : ℝ))
  have hL := ((tendsto_normalizedBoundaryLogMoment_regime P t ht).sub_const (t * (d + eps))).add hLogN
  rw [add_zero] at hL
  filter_upwards [hSmall, hv.eventually_lt_const hV, hL.eventually_const_lt hA] with n hn hVn hLn
  let N : ℝ := n + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hA' (σ : Configuration (n + 1)) (hσ : σ ∈ A n) :
      u n ≤ (bottomExit σ : ℝ) ∧ (bottomExit σ : ℝ) ≤ (d + eps) * N := by
    have h := abs_lt.mp (Finset.mem_filter.mp hσ).2
    have hLo : u n / N ≤ (bottomExit σ : ℝ) / N := by
      change u n / N < d - eps at hVn
      linarith only [hVn, h.1]
    have hHi : (bottomExit σ : ℝ) / N ≤ d + eps := by linarith only [h.2]
    exact ⟨(div_le_div_iff_of_pos_right hN).mp hLo, (div_le_iff₀ hN).mp hHi⟩
  have hP := (mul_le_mul_of_nonneg_left hn (Real.exp_nonneg _)).trans
    (boundary_tail_tilt_lower W ht.le (u n) (d + eps) (A n) hA')
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hPos := (mul_pos (Real.exp_pos _) hh).trans_le hP
  refine ⟨hPos, hLn.trans_le ?_⟩
  have hLog := Real.log_le_log (mul_pos (Real.exp_pos _) hh) hP
  rw [Real.log_mul (Real.exp_ne_zero _) hh.ne', Real.log_exp] at hLog
  change normalizedBoundaryLogMoment W n t - t * (d + eps) + Real.log (1 / 2 : ℝ) / N ≤
    Real.log (upperTailProbability W 0 (u n)) / N
  apply (le_div_iff₀ hN).mpr
  convert hLog using 1
  field_simp
  ring

private theorem bottomTail_wallRate (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P)
    (u : ℕ → ℝ) (hu : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 (1 - y))) :
    (∀ᶠ n in atTop, 0 < upperTailProbability P.weights (0 : Fin (n + 1)) (u n)) ∧
    Tendsto (fun n => fixedRowLogTail P (0 : Fin (n + 1)) (u n)) atTop (𝓝 (-wallRate P y)) := by
  let θ := wallRateTilt P y
  let F := boundaryFreeEnergyForRegime P
  obtain ⟨hθ, hd⟩ := wallRateTilt_spec P hy
  have hLower (a : ℝ) (ha : a < -wallRate P y) :
      ∀ᶠ n in atTop, 0 < upperTailProbability P.weights (0 : Fin (n + 1)) (u n) ∧
        a < fixedRowLogTail P (0 : Fin (n + 1)) (u n) := by
    let f (t : ℝ) := F t - t * secantMeanAtTilt P t
    have he : f θ = -wallRate P y := by
      change F θ - θ * secantMeanAtTilt P θ = -((1 - y) * θ - F θ)
      rw [hd]
      ring
    have hC : ContinuousAt f θ := (hasDerivAt_boundaryFreeEnergyForRegime P hθ).continuousAt.sub
      (continuous_id.continuousAt.mul (hasDerivAt_secantMeanAtTilt P hθ).continuousAt)
    have hNear : ∀ᶠ t in 𝓝[>] θ, θ < t := self_mem_nhdsWithin
    have htA : ∀ᶠ t in 𝓝[>] θ, a < f t :=
      (hC.tendsto.eventually_const_lt (he.symm ▸ ha)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, haT⟩ := (hNear.and htA).exists
    have ht0 := hθ.trans ht
    have hS := secantMeanAtTilt_strictMonoOn P hθ ht0 ht
    exact eventually_bottomTail_lower P ht0 u hu (hd ▸ hS) haT
  have hPos := (hLower _ (sub_lt_self (-wallRate P y) zero_lt_one)).mono fun _ hn => hn.1
  refine ⟨hPos, tendsto_order.mpr ⟨fun a ha => (hLower a ha).mono fun _ hn => hn.2, ?_⟩⟩
  intro a ha
  have h := (tendsto_normalizedBoundaryLogMoment_regime P θ hθ).sub (hu.const_mul θ)
  have hE : F θ - θ * (1 - y) = -wallRate P y := by
    change F θ - θ * (1 - y) = -((1 - y) * θ - F θ)
    ring
  rw [hE] at h
  filter_upwards [hPos, h.eventually_lt_const ha] with n hn hL
  have hMark := exp_mul_upperTailProbability_le_fixedRowMoment P.weights (0 : Fin (n + 1)) hθ.le (u n)
  rw [fixedRowMoment_bottom] at hMark
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hn) hMark
  rw [Real.log_mul (Real.exp_ne_zero _) hn.ne', Real.log_exp] at hl
  apply lt_of_le_of_lt _ hL
  let N : ℝ := n + 1
  have hN : 0 < N := by dsimp [N]; positivity
  change Real.log (upperTailProbability P.weights 0 (u n)) / N ≤
    Real.log (boundaryMoment P.weights n θ) / N - θ * (u n / N)
  apply (div_le_iff₀ hN).mpr
  field_simp [hN.ne']
  linarith only [hl]

private theorem upperTailProbability_wall_eq_bottom {n : ℕ} (W : Weights) (r : Fin (n + 1)) :
    upperTailProbability W r (n + 1 : ℝ) =
      upperTailProbability W (0 : Fin (n + 1)) ((n + 1 : ℝ) - (r.val : ℝ)) := by
  classical
  unfold upperTailProbability
  calc
    _ = ∑ σ : Configuration (n + 1), if exitPosition σ r = (n + 1 : ℕ) then σ.probability W else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      have hBound := (exitPosition_bounds σ r).2
      have h : (n + 1 : ℝ) ≤ (exitPosition σ r : ℝ) ↔ exitPosition σ r = (n + 1 : ℕ) := by
        constructor
        · intro h
          have h' : ((n + 1 : ℕ) : ℤ) ≤ exitPosition σ r := by exact_mod_cast h
          exact le_antisymm hBound h'
        · intro h
          rw [h]
          norm_cast
      simp only [h]
    _ = ∑ σ : Configuration (n + 1), if n + 1 - r.val ≤ bottomExit σ then σ.probability W else 0 :=
      rightWall_probability_eq_bottomTail W r
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← bottomExit_eq_exitPosition, Int.cast_natCast]
      have hr : r.val ≤ n + 1 := r.isLt.le
      have h : n + 1 - r.val ≤ bottomExit σ ↔ (n + 1 : ℝ) - (r.val : ℝ) ≤ ↑(bottomExit σ) := by
        have hCast : ((n + 1 - r.val : ℕ) : ℝ) = (n + 1 : ℝ) - (r.val : ℝ) := by
          rw [Nat.cast_sub hr, Nat.cast_add, Nat.cast_one]
        rw [← hCast, Nat.cast_le]
      simp only [h]

private theorem exactWall_logTail (P : Parameters) {y : ℝ} (hY : y ∈ arcticHeightRange P)
    (r : (n : ℕ) → Fin (n + 1))
    (hy : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y)) :
    (∀ᶠ n in atTop, 0 < upperTailProbability P.weights (r n) (n + 1 : ℝ)) ∧
    Tendsto (fun n => fixedRowLogTail P (r n) (n + 1 : ℝ)) atTop (𝓝 (-wallRate P y)) := by
  let u (n : ℕ) := (n + 1 : ℝ) - ((r n).val : ℝ)
  have hy0 := hy.sub tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [sub_zero, ← sub_div, add_sub_cancel_right] at hy0
  have hu : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 (1 - y)) := by
    refine (hy0.const_sub 1).congr fun n => ?_
    dsimp [u]
    rw [sub_div, div_self (by positivity : (n + 1 : ℝ) ≠ 0)]
  obtain ⟨hP, hL⟩ := bottomTail_wallRate P hY u hu
  refine ⟨hP.mono (fun n hn => ?_), hL.congr (fun n => ?_)⟩
  · rwa [upperTailProbability_wall_eq_bottom]
  · unfold fixedRowLogTail
    rw [upperTailProbability_wall_eq_bottom]

/-- For thresholds approaching the wall from within the square, the exponent is the wall value (4.7). -/
theorem tendsto_fixedRowLogTail_wall (P : Parameters) {y : ℝ} (hY : y ∈ arcticHeightRange P)
    (r : (n : ℕ) → Fin (n + 1)) (u : ℕ → ℝ)
    (hU : ∀ᶠ n in atTop, u n ≤ (n + 1 : ℝ))
    (hx : Tendsto (fun n => u n / (n + 1 : ℝ)) atTop (𝓝 1))
    (hy : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => fixedRowLogTail P (r n) (u n)) atTop (𝓝 (-wallRate P y)) := by
  obtain ⟨hPosWall, hWall⟩ := exactWall_logTail P hY r hy
  have hLower : ∀ᶠ n in atTop, 0 < upperTailProbability P.weights (r n) (u n) ∧
      fixedRowLogTail P (r n) (n + 1 : ℝ) ≤ fixedRowLogTail P (r n) (u n) := by
    filter_upwards [hPosWall, hU] with n hn hN
    have hM := upperTailProbability_antitone P.weights (r n) hN
    exact ⟨hn.trans_le hM, div_le_div_of_nonneg_right (Real.log_le_log hn hM) (by positivity)⟩
  apply tendsto_order.mpr
  refine ⟨fun a ha => ((hWall.eventually_const_lt ha).and hLower).mono (fun _ hn => hn.1.trans_le hn.2.2), ?_⟩
  intro a ha
  obtain ⟨t, ht, htA⟩ := ((eventually_mem_largeDeviationDomain_wall P hY).and
    ((tendsto_arcticRate_wall P hY).neg.eventually_lt_const ha)).exists
  let z (n : ℕ) := t * (n + 1 : ℝ)
  have hZ : Tendsto (fun n => z n / (n + 1 : ℝ)) atTop (𝓝 t) := by
    have h (n : ℕ) : z n / (n + 1 : ℝ) = t := mul_div_cancel_right₀ _ (by positivity)
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t))
  have hB := (tendsto_fixedRowLogTail_arcticRate P ht r z hZ hy).eventually_lt_const htA
  filter_upwards [hx.eventually_const_lt ht.2.2, hB, hLower] with n hn hnB hnP
  have hZT : z n ≤ u n := ((lt_div_iff₀ (by positivity : 0 < (n + 1 : ℝ))).mp hn).le
  have hM := upperTailProbability_antitone P.weights (r n) hZT
  exact (div_le_div_of_nonneg_right (Real.log_le_log hnP.1 hM) (by positivity)).trans_lt hnB

end

end SixVertexJams.Probe
