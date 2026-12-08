import AggarwalHuang.DysonDampedCutFarGeometry

/-! # The fixed endpoint logarithm is uniformly controlled below the tiny cutoff -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem ExponentialCutFarGeometryData.mono_log_budget {δ C₀ C D s K : ℝ} {w v z : ℂ}
    (h : ExponentialCutFarGeometryData δ C₀ C (C+11*s) K w v z) (hCD : C ≤ D) :
    ExponentialCutFarGeometryData δ C₀ D (D+11*s) K w v z := {
  delta_pos := h.delta_pos
  gauge := h.gauge
  w_ne := h.w_ne
  w_ne_conj := h.w_ne_conj
  v_ne := h.v_ne
  v_ne_conj := h.v_ne_conj
  scaled_w := h.scaled_w
  scaled_w_conj := h.scaled_w_conj
  scaled_v := h.scaled_v
  scaled_v_conj := h.scaled_v_conj
  log_delta := h.log_delta.trans hCD
  log_w := h.log_w.trans (add_le_add_left hCD _)
  log_w_conj := h.log_w_conj.trans (add_le_add_left hCD _)
  log_v := h.log_v.trans (add_le_add_left hCD _)
  log_v_conj := h.log_v_conj.trans (add_le_add_left hCD _) }

theorem abs_log_phase_sub_endpoint_le_four_log {P c r : ℝ} (hP : 1000000 ≤ P)
    (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹)
    (hr : 0 ≤ r) (hTiny : r ≤ (P^2)⁻¹/10000) :
    r ≠ c ∧ |Real.log (|r-c|)| ≤ 4*Real.log P := by
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hrc : r < c := by linarith only [hcLower,hTiny,hε]
  have hGapLower : (P^2)⁻¹/4 ≤ |r-c| := by rw [abs_of_neg (sub_neg.mpr hrc)];linarith only [hcLower,hTiny,hε]
  have hGapPos : 0 < |r-c| := (by positivity : 0 < (P^2)⁻¹/4).trans_le hGapLower
  have hGapUpper : |r-c| ≤ 1 := by
    rw [abs_of_neg (sub_neg.mpr hrc)]
    have hεHalf : (P^2)⁻¹ ≤ 1/2 := by
      have h := inv_anti₀ (by norm_num : (0:ℝ)<2) (by nlinarith only [hP2,sq_nonneg (P-2)] : (2:ℝ) ≤ P^2)
      norm_num at h
      exact h
    linarith only [hcUpper,hr,hεHalf]
  have hLog := Real.log_le_log (by positivity : 0 < (P^2)⁻¹/4) hGapLower
  rw [Real.log_div (by positivity : (P^2)⁻¹ ≠ 0) (by norm_num),Real.log_inv,Real.log_pow] at hLog
  have hLogFour := Real.log_le_log (by norm_num : (0:ℝ)<4)
    (by nlinarith only [hP2,sq_nonneg (P-2)] : (4:ℝ) ≤ P^2)
  rw [Real.log_pow] at hLogFour
  norm_num only [Nat.cast_ofNat] at hLog hLogFour
  rw [abs_of_nonpos (Real.log_nonpos hGapPos.le hGapUpper)]
  exact ⟨hrc.ne,by nlinarith only [hLog,hLogFour]⟩

end
end AggarwalHuang
