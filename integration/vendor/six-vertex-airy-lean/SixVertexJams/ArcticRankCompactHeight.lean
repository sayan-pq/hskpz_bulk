import SixVertexJams.ArcticRankWindowGeometry

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe
open scoped Topology

noncomputable section

def arcticReferenceIntercept (P : Parameters) (n : ℕ) (u h : ℝ) : ℝ :=
  (n + 1 : ℝ) * curveAbscissaAtTilt P u - stepMean P.weights u * probeRowCenter P n u +
    h * probeVerticalScale P n u

theorem arcticEnsemble_grid_ge_iff (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    (j : ℕ) {u : ℝ} (hu : 0 < u) {r : ℕ} (hr : r ≤ n + 1) (h : ℝ) :
    h ≤ arcticEnsemble P σ u j (arcticGridTime P n u r) ↔
      arcticReferenceIntercept P n u h + stepMean P.weights u * r ≤ (rankPosition σ j r : ℝ) := by
  unfold arcticGridTime
  rw [arcticEnsemble_grid P σ j hu hr, le_div_iff₀ (probeVerticalScale_pos P n hu)]
  unfold arcticReferenceIntercept
  constructor <;> intro h' <;> linarith only [h', mul_sub (stepMean P.weights u) (r : ℝ) (probeRowCenter P n u)]

/-- A common affine lower bound for consecutive lattice samples also
bounds their continuous interpolation. -/
theorem rankInterpolation_ge_affine (σ : Configuration N) (j : ℕ) {r a v : ℝ}
    (hr : 0 ≤ r) (hN : r < N)
    (hL : a + v * (⌊r⌋₊ : ℝ) ≤ (rankPosition σ j ⌊r⌋₊ : ℝ))
    (hR : a + v * ((⌊r⌋₊ + 1 : ℕ) : ℝ) ≤ (rankPosition σ j (⌊r⌋₊ + 1) : ℝ)) :
    a + v * r ≤ rankInterpolation σ j r := by
  let q := ⌊r⌋₊
  let θ := r - (q : ℝ)
  have hθ : θ ∈ Icc 0 1 := bracket_weight hr
  have hq : q < N := by exact_mod_cast (Nat.floor_le hr).trans_lt hN
  have he : (q : ℝ) + θ = r := by dsimp [θ]; ring
  have h0 := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hθ.2)
  have h1 := mul_le_mul_of_nonneg_left hR hθ.1
  rw [← he, rankInterpolation_between σ j q hθ hq]
  push_cast at h1
  change a + v * ((q : ℝ) + θ) ≤ _
  nlinarith only [h0, h1]

theorem arcticEnsemble_ge_of_bracket (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    (j : ℕ) {u t : ℝ} (hu : 0 < u) (h : ℝ)
    (hRow : 0 ≤ arcticRowTime P n u t) (hN : arcticRowTime P n u t < n + 1)
    (hL : arcticReferenceIntercept P n u h + stepMean P.weights u * (⌊arcticRowTime P n u t⌋₊ : ℝ) ≤
      (rankPosition σ j ⌊arcticRowTime P n u t⌋₊ : ℝ))
    (hR : arcticReferenceIntercept P n u h + stepMean P.weights u * ((⌊arcticRowTime P n u t⌋₊ + 1 : ℕ) : ℝ) ≤
      (rankPosition σ j (⌊arcticRowTime P n u t⌋₊ + 1) : ℝ)) :
    h ≤ arcticEnsemble P σ u j t := by
  have hx := rankInterpolation_ge_affine σ j hRow (by exact_mod_cast hN) hL hR
  simp only [arcticEnsemble, ContinuousMap.coe_mk, le_div_iff₀ (probeVerticalScale_pos P n hu)]
  unfold arcticReferenceIntercept arcticRowTime at hx
  linarith only [hx, mul_add (stepMean P.weights u) (probeRowCenter P n u) (probeTimeScale P n u * t),
    mul_assoc (stepMean P.weights u) (probeTimeScale P n u) t]

/-- Both windows must contain a point above the threshold for the
stopping domain to be formed. -/
def arcticRankWitnessFailure (P : Parameters) {n : ℕ} (u : ℝ) (j : ℕ) (A B K : ℝ)
    (σ : Configuration (n + 1)) : Prop :=
  (∀ r ∈ arcticClockRows P n u (-B) (-A), arcticEnsemble P σ u j (arcticGridTime P n u r) < -K) ∨
  (∀ r ∈ arcticClockRows P n u A B, arcticEnsemble P σ u j (arcticGridTime P n u r) < -K)

def arcticRankLowerFailure (P : Parameters) {n : ℕ} (u : ℝ) (j : ℕ) (T K : ℝ)
    (σ : Configuration (n + 1)) : Prop :=
  ∃ t : ℝ, |t| ≤ T ∧ arcticEnsemble P σ u j t < -K

set_option maxHeartbeats 1600000 in
/-- The stopped scalar lower estimate in arctic coordinates, uniform in
the tilt. Only failure of the two witnesses or of the previous curve's
compact lower bound contributes to the error beyond the exponential tail. -/
theorem exists_arcticRank_compact_lower_bound (P : Parameters) {u₀ u₁ T A B : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hT : 0 ≤ T) (hA : T + 1 < A) (hB : A ≤ B)
    (j : ℕ) :
    ∃ C > 0, ∃ c > 0, ∃ e > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      ∀ (K D : ℝ), 0 ≤ D →
      probabilityOnConfigurations P.weights (arcticRankLowerFailure (n := n) P u j T (K + D)) ≤
        probabilityOnConfigurations P.weights (arcticRankWitnessFailure (n := n) P u j A B K) +
        probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
          0 < j ∧ arcticRankLowerFailure P u (j - 1) B K σ) +
        C * Real.exp (-c * min (e * D ^ 2) (e * D)) := by
  let I := Icc u₀ u₁
  let speed := stepMean P.weights
  let S := speed '' I
  have hS : IsCompact S := isCompact_Icc.image_of_continuousOn fun u hu =>
    (hasDerivAt_stepMean P.weights (hu₀.trans_le hu.1)).continuousAt.continuousWithinAt
  have hSpos : S ⊆ Ioi 0 := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp only [speed]
    rw [stepMean_eq_rowSlope]
    exact rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _) (hu₀.trans_le hu.1)
  obtain ⟨C, hC, c, hc, hTail⟩ := exists_rankWindow_lowerTail P.weights P.weights_admissible hS hSpos
  let τ := arcticTimeScale P
  let χ := arcticPhaseScale P
  have hContτ : ContinuousOn τ I := fun u hu =>
    (continuousAt_arcticTimeScale P (hu₀.trans_le hu.1)).continuousWithinAt
  have hContχ : ContinuousOn χ I := fun u hu =>
    (continuousAt_arcticPhaseScale P (hu₀.trans_le hu.1)).continuousWithinAt
  obtain ⟨uMin, huMin, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hContτ
  obtain ⟨uMax, huMax, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU) hContτ
  obtain ⟨uχ, huχ, hχ⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hContχ
  have hMin₀ : 0 < τ uMin := arcticTimeScale_pos P (hu₀.trans_le huMin.1)
  have hMax₀ : 0 < τ uMax := arcticTimeScale_pos P (hu₀.trans_le huMax.1)
  have hχ₀ : 0 < χ uχ := arcticPhaseScale_pos P (hu₀.trans_le huχ.1)
  have hB₀ : 0 < B := by linarith only [hB, hA, hT]
  let e := min (χ uχ ^ 2 / (2 * B * τ uMax)) (χ uχ)
  have he : 0 < e := lt_min (by positivity) hχ₀
  refine ⟨C, hC, c, hc, e, he, ?_⟩
  have hNtop : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have hQtop : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hNtop
  have hHtop : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hNtop
  filter_upwards [hQtop.eventually_ge_atTop 1, hHtop.eventually_ge_atTop (1 / τ uMin),
    eventually_arcticRowTime_in_rank_range P hu₀ hU hB₀.le j] with n hQ hH hRows
  intro u hu K D hD₀
  have hu' := hu₀.trans_le hu.1
  let H := probeTimeScale P n u
  let Q := probeVerticalScale P n u
  let R := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
  let v := speed u
  let a := arcticReferenceIntercept P n u (-K)
  let U := D * Q
  have hH₀ : 0 < H := probeTimeScale_pos P n hu'
  have hQ₀ : 0 < Q := probeVerticalScale_pos P n hu'
  have hH1 : 1 ≤ H := by
    have h := (div_le_iff₀ hMin₀).mp hH
    have hτ := (hMin hu)
    have hN : 0 ≤ (n + 1 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have ht := mul_le_mul_of_nonneg_right hτ hN
    change 1 ≤ τ u * (((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))
    push_cast
    linarith only [h, ht]
  let geom := arcticRankWindowGeometry P n j hu' hT hA hB hH1 (hRows u hu)
  let span := arcticClockRows P n u (-B) B
  let center := arcticClockRows P n u (-(T + 1)) (T + 1)
  have hvS : v ∈ S := ⟨u, hu, rfl⟩
  have hU₀ : 0 ≤ U := mul_nonneg hD₀ hQ₀.le
  have hSpanPos : 0 < 2 * B * H := by positivity
  have hTail' := hTail geom.windows span center (L := 2 * B * H) (a := a) (v := v) (u := U)
    hSpanPos hvS hU₀ geom.length_le geom.span geom.center
  have hRef : arcticReferenceIntercept P n u (-(K + D)) = a - U := by
    unfold arcticReferenceIntercept
    dsimp only [a, U, Q, arcticReferenceIntercept]
    ring
  have hLowCall : ∀ σ : Configuration (n + 1), arcticRankLowerFailure P u j T (K + D) σ →
      ∃ t ∈ center, (rankPosition σ j t : ℝ) < a + v * t - U := by
    intro σ h
    obtain ⟨t, ht, hlt⟩ := h
    obtain ⟨hR₀, hR₁, hLeft, hRight⟩ := geom.bracket t ht
    by_contra! hNeg
    have hL := hNeg _ hLeft
    have hR := hNeg _ hRight
    have h := arcticEnsemble_ge_of_bracket P σ j hu' (-(K + D)) hR₀ hR₁
      (by rw [hRef]; linarith only [hL]) (by rw [hRef]; linarith only [hR])
    exact (not_lt_of_ge h) hlt
  have hWitnessEq (σ : Configuration (n + 1)) :
      ((∀ r ∈ geom.windows.left, ¬ RankWitnessWindows.witness j a v σ r) ∨
        (∀ r ∈ geom.windows.right, ¬ RankWitnessWindows.witness j a v σ r)) ↔
        arcticRankWitnessFailure P u j A B K σ := by
    unfold arcticRankWitnessFailure
    rw [geom.left_eq, geom.right_eq]
    apply or_congr
    · refine forall_congr' fun r => imp_congr_right fun hr => ?_
      have hrN := ((mem_arcticClockRows P n u (-B) (-A) r).mp hr).1
      change ¬ a + v * r ≤ (rankPosition σ j r : ℝ) ↔ _
      rw [← arcticEnsemble_grid_ge_iff P σ j hu' hrN (-K), not_le]
    · refine forall_congr' fun r => imp_congr_right fun hr => ?_
      have hrN := ((mem_arcticClockRows P n u A B r).mp hr).1
      change ¬ a + v * r ≤ (rankPosition σ j r : ℝ) ↔ _
      rw [← arcticEnsemble_grid_ge_iff P σ j hu' hrN (-K), not_le]
  have hUpperFail : ∀ σ : Configuration (n + 1), ¬ rankUpperGood j span a v σ →
      0 < j ∧ arcticRankLowerFailure P u (j - 1) B K σ := by
    intro σ h
    simp only [rankUpperGood, Classical.not_imp, not_forall, not_le] at h
    obtain ⟨hj, r, hr, hBad⟩ := h
    have hr' := (mem_arcticClockRows P n u (-B) B r).mp hr
    refine ⟨hj, arcticGridTime P n u r, abs_le.mpr hr'.2, ?_⟩
    apply lt_of_not_ge
    intro hGe
    exact (not_le_of_gt hBad) ((arcticEnsemble_grid_ge_iff P σ (j - 1) hu' hr'.1 (-K)).mp hGe)
  have hQeq : Q = χ u * R := by dsimp only [Q, χ, R, probeVerticalScale]; push_cast; rfl
  have hHeq : H = τ u * R ^ 2 := by
    dsimp only [H, τ, R, probeTimeScale]
    push_cast
    rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_mul_natCast (by positivity)]
  have hχu : χ uχ ≤ χ u := hχ hu
  have hτu : τ u ≤ τ uMax := hMax hu
  have hPosτ := arcticTimeScale_pos P hu'
  have hEqRatio : U ^ 2 / (2 * B * H) = D ^ 2 * χ u ^ 2 / (2 * B * τ u) := by
    have hRn : R ≠ 0 := (zero_lt_one.trans_le hQ).ne'
    have hBne := hB₀.ne'
    have hτne := hPosτ.ne'
    dsimp only [U]
    rw [hQeq, hHeq]
    field_simp
  have hExp : min (e * D ^ 2) (e * D) ≤ min (U ^ 2 / (2 * B * H)) U := by
    apply min_le_min
    · rw [hEqRatio]
      have hQratio : χ uχ ^ 2 / (2 * B * τ uMax) ≤ χ u ^ 2 / (2 * B * τ u) :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hχ₀.le hχu 2) (by positivity)).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left hτu (by positivity)))
      rw [mul_div_assoc, mul_comm e]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hQratio) (sq_nonneg D)
    · have hq : e ≤ Q := by
        rw [hQeq]
        exact (min_le_right _ _).trans (hχu.trans (le_mul_of_one_le_right (hχ₀.le.trans hχu) hQ))
      dsimp only [U]
      simpa only [mul_comm D e] using mul_le_mul_of_nonneg_left hq hD₀
  have hExp' := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hExp (neg_nonpos.mpr hc.le))) hC.le
  rw [show (fun σ : Configuration (n + 1) =>
      (∀ r ∈ geom.windows.left, ¬ RankWitnessWindows.witness j a v σ r) ∨
        (∀ r ∈ geom.windows.right, ¬ RankWitnessWindows.witness j a v σ r)) =
      arcticRankWitnessFailure P u j A B K from funext fun σ => propext (hWitnessEq σ)] at hTail'
  have hLow := (probabilityOnConfigurations_mono P.weights hLowCall).trans hTail'
  have hUp := probabilityOnConfigurations_mono P.weights hUpperFail
  linarith only [hLow, hUp, hExp']

end

end SixVertexJams.WindowLowerTail
