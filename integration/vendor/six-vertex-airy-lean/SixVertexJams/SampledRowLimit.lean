import SixVertexJams.JointRowTransform
import SixVertexJams.SampledRowTilt
import SixVertexJams.MeanRejectionLimits
import SixVertexJams.AFMeanRejectionLimits

/-!
# The joint log-moment limit in all three regimes
-/

namespace SixVertexJams.Probe

open Set Filter
open scoped Topology

noncomputable section

private theorem jointRowLogMoment_bounds_of_rejection {W : Weights} (hW : W.admissible)
    (n : ℕ) {lam k ψ l u : ℝ} (hLam : 0 < lam) (hk : 0 ≤ k) (hl : 0 < l)
    (hBelow : l ≤ Real.exp (-(n + 1 : ℝ) * ψ) * meanRejectionTransform W n lam k)
    (hAbove : Real.exp (-(n + 1 : ℝ) * ψ) * meanRejectionTransform W n lam k ≤ u) :
    |jointRowLogMoment W n k (stepLogTransform W lam k) - (ψ + k)| ≤
      (|Real.log l| + |Real.log u| + k + Real.log (n + 1 : ℝ)) / (n + 1 : ℝ) := by
  let N : ℝ := n + 1
  let M := meanRejectionTransform W n lam k
  let Z := jointRowTransform W n k (stepLogTransform W lam k)
  let z := Real.exp (-N * ψ) * M
  have hN : 0 < N := by unfold N; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hZ := jointRowTransform_bounds W hW n hLam hk
  have hM : 0 < M :=
    pos_of_mul_pos_right (show 0 < z from hl.trans_le hBelow) (Real.exp_nonneg _)
  have hZpos : 0 < Z := (mul_pos (Real.exp_pos _) hM).trans_le hZ.1
  have hz : 0 < z := hl.trans_le hBelow
  have hLogM : Real.log M = Real.log z + N * ψ := by
    unfold z
    rw [Real.log_mul (Real.exp_ne_zero _) hM.ne', Real.log_exp]
    ring
  have hLow := Real.log_le_log (mul_pos (Real.exp_pos (k * N)) hM) hZ.1
  have hUpper := Real.log_le_log hZpos hZ.2
  rw [Real.log_mul (Real.exp_ne_zero _) hM.ne', Real.log_exp, hLogM] at hLow
  rw [Real.log_mul (mul_ne_zero hN.ne' (Real.exp_ne_zero _)) hM.ne',
    Real.log_mul hN.ne' (Real.exp_ne_zero _), Real.log_exp, hLogM] at hUpper
  have hL := Real.log_le_log hl hBelow
  have hU := Real.log_le_log hz hAbove
  change Real.log l ≤ Real.log z at hL
  change k * N + (Real.log z + N * ψ) ≤ Real.log Z at hLow
  have hLogN := Real.log_nonneg hN1
  have hLowerAbs := neg_abs_le (Real.log l)
  have hUpperAbs := le_abs_self (Real.log u)
  change |Real.log (Z / N) / N - (ψ + k)| ≤
    (|Real.log l| + |Real.log u| + k + Real.log N) / N
  rw [Real.log_div hZpos.ne' hN.ne',
    show (Real.log Z - Real.log N) / N - (ψ + k) =
      (Real.log Z - Real.log N - (ψ + k) * N) / N by field_simp,
    abs_div, abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  rw [abs_le]
  dsimp only [N] at hLow hUpper ⊢
  constructor <;> linarith [abs_nonneg (Real.log l), abs_nonneg (Real.log u)]

theorem tendsto_log_add_div_nat :
    Tendsto (fun n : ℕ => Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)

open Spectral BoundaryTransform

/-- The limit in (4.3), using the explicit walk tilt from (4.2). -/
def jointRowRate (P : Parameters) (F : ℝ → ℝ) (k h : ℝ) : ℝ :=
  let lam := sampledRowTilt ((P.weights.c / P.weights.b) ^ 2) k h
  F (lam + k) - F lam

def continuousJointRowRate (P : Parameters) (k h : ℝ) : ℝ :=
  jointRowRate P (boundaryFreeEnergyCandidate P (continuousHReal P)) k h

def afJointRowRate (P : Parameters) (k h : ℝ) : ℝ :=
  jointRowRate P (boundaryFreeEnergyCandidate P (afHReal P)) k h

/-- Transfer the compact upper and lower estimates for the rejection
transform to the locally uniform joint-row limit by (4.5). -/
theorem tendstoUniformlyOn_jointRowLogMoment_of_rejection (P : Parameters) (F : ℝ → ℝ)
    (hBounds : ∀ K : Set (ℝ × ℝ), IsCompact K →
      (∀ q ∈ K, 0 < q.1 ∧ 0 < q.1 + q.2) →
      ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n : ℕ in atTop, ∀ q ∈ K,
        let ψ := F (q.1 + q.2) - F q.1 - q.2
        let z := Real.exp (-(n + 1 : ℝ) * ψ) * meanRejectionTransform P.weights n q.1 q.2
        l ≤ z ∧ z ≤ u)
    (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ q.2 < 0) :
    TendstoUniformlyOn (fun n (q : ℝ × ℝ) => jointRowLogMoment P.weights n q.1 q.2)
      (fun q => jointRowRate P F q.1 q.2) atTop J := by
  let w := ((P.weights.c / P.weights.b) ^ (2 : ℕ))
  have hw : 0 < w := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let a (q : ℝ × ℝ) := sampledRowTilt w q.1 q.2
  let m (q : ℝ × ℝ) := (a q, q.1)
  let K := m '' J
  have ha : ContinuousOn a J := by
    intro q hq
    exact (analyticAt_sampledRowTilt hw (hDom q hq).1 (hDom q hq).2).continuousAt.continuousWithinAt
  have hK : IsCompact K := hJ.image_of_continuousOn (ha.prodMk continuous_fst.continuousOn)
  have hKdom (q : ℝ × ℝ) (hq : q ∈ K) : 0 < q.1 ∧ 0 < q.1 + q.2 := by
    obtain ⟨p, hp, rfl⟩ := hq
    have h := sampledRowTilt_pos hw (hDom p hp).1 (hDom p hp).2
    exact ⟨h, add_pos h (hDom p hp).1⟩
  obtain ⟨l, u, hl, _, hB⟩ := hBounds K hK hKdom
  have hBounded := (hJ.image continuous_fst).bddAbove
  obtain ⟨C, hC⟩ := hBounded
  let A := |Real.log l| + |Real.log u| + C
  have hRate : Tendsto (fun n : ℕ => (A + Real.log (n + 1 : ℝ)) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have hAm := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul A
    have h := hAm.add tendsto_log_add_div_nat
    simpa only [add_zero, mul_zero, div_eq_mul_inv, one_mul, add_mul] using h
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  filter_upwards [hB, hRate.eventually (gt_mem_nhds heps)] with n hn hne q hq
  have hDomQ := hDom q hq
  have hmq : m q ∈ K := ⟨q, hq, rfl⟩
  have hμ := hn (m q) hmq
  have hk := hDomQ.1
  have hLam := sampledRowTilt_pos hw hk hDomQ.2
  have hEq : stepLogTransform P.weights (a q) q.1 = q.2 :=
    sampledRowTilt_solves hw hk hDomQ.2
  have hShift : (F (a q + q.1) - F (a q) - q.1) + q.1 = jointRowRate P F q.1 q.2 := by
    unfold jointRowRate a w
    ring
  have h := jointRowLogMoment_bounds_of_rejection P.weights_admissible n hLam hk.le hl hμ.1 hμ.2
  rw [hEq, hShift] at h
  have hCq : q.1 ≤ C := hC (mem_image_of_mem _ hq)
  have hD : (|Real.log l| + |Real.log u| + q.1 + Real.log (n + 1 : ℝ)) / (n + 1 : ℝ) ≤
      (A + Real.log (n + 1 : ℝ)) / (n + 1 : ℝ) :=
    div_le_div_of_nonneg_right (by dsimp [A]; linarith) (by positivity)
  rw [Real.dist_eq, abs_sub_comm]
  exact (h.trans hD).trans_lt hne

/-- Lemma 4.1, equation (4.3), in regimes D and C. -/
theorem tendstoUniformlyOn_continuousJointRowLogMoment (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ q.2 < 0) :
    TendstoUniformlyOn (fun n (q : ℝ × ℝ) => jointRowLogMoment P.weights n q.1 q.2)
      (fun q => continuousJointRowRate P q.1 q.2) atTop J :=
  tendstoUniformlyOn_jointRowLogMoment_of_rejection P (boundaryFreeEnergyCandidate P (continuousHReal P))
    (continuous_normalizedMeanRejection_eventually_bounded P hr) J hJ hDom

/-- Lemma 4.1, equation (4.3), in regime AF. -/
theorem tendstoUniformlyOn_afJointRowLogMoment (P : Parameters)
    (hr : P.regime = .antiferroelectric) (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ q.2 < 0) :
    TendstoUniformlyOn (fun n (q : ℝ × ℝ) => jointRowLogMoment P.weights n q.1 q.2)
      (fun q => afJointRowRate P q.1 q.2) atTop J :=
  tendstoUniformlyOn_jointRowLogMoment_of_rejection P (boundaryFreeEnergyCandidate P (afHReal P))
    (af_normalizedMeanRejection_eventually_bounded P hr) J hJ hDom

end

end SixVertexJams.Probe
