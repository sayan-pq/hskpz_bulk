import SixVertexJams.ProbeScalingLimit
import SixVertexJams.AnchoredProbeWindowLength

/-!
# Quantities at the arctic scales of the anchored probe
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Spectral
open scoped Topology

noncomputable section

/-- Vertical arctic scale for the probe, including the system size. -/
def probeVerticalScale (P : Parameters) (n : ℕ) (u : ℝ) : ℝ :=
  arcticPhaseScale P u * ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)

/-- Rows per rescaled unit of arctic time. -/
def probeTimeScale (P : Parameters) (n : ℕ) (u : ℝ) : ℝ :=
  arcticTimeScale P u * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)

/-- The unrounded tangent center in the row coordinate. -/
def probeRowCenter (P : Parameters) (n : ℕ) (u : ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * curveHeightAtTilt P u

theorem probeVerticalScale_pos (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < probeVerticalScale P n u := by
  unfold probeVerticalScale
  exact mul_pos (arcticPhaseScale_pos P hu) (Real.rpow_pos_of_pos (by positivity) _)

theorem probeTimeScale_pos (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < probeTimeScale P n u := by
  unfold probeTimeScale
  exact mul_pos (arcticTimeScale_pos P hu) (Real.rpow_pos_of_pos (by positivity) _)

theorem curveHeightAtTilt_mem_unit (P : Parameters) {u : ℝ} (hu : 0 < u) :
    curveHeightAtTilt P u ∈ Ioo 0 1 := by
  have hk := curveHeightAtTilt_mem_range P hu
  exact ⟨hk.1, hk.2.trans (by linarith only [(lowerEndpointAbscissa_pos_lt_one P).1])⟩

/-- The anchor is the integer part of the arctic center. -/
def arcticProbeAnchor (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) : Fin (n + 1) :=
  ⟨⌊probeRowCenter P n u⌋₊, by
    have h := curveHeightAtTilt_mem_unit P hu
    have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hFloor := Nat.floor_le (mul_nonneg hN.le h.1.le)
    exact_mod_cast hFloor.trans_lt (mul_lt_of_lt_one_right hN h.2)⟩

theorem arcticProbeAnchor_offset_mem (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    probeRowCenter P n u - ((arcticProbeAnchor P n hu).val : ℝ) ∈ Icc 0 1 := by
  have hy := curveHeightAtTilt_mem_unit P hu
  have hC : 0 ≤ probeRowCenter P n u := mul_nonneg (by positivity) hy.1.le
  constructor
  · exact sub_nonneg.mpr (Nat.floor_le hC)
  · exact (sub_le_iff_le_add').mpr (Nat.lt_floor_add_one _).le

theorem continuumProbeTilt_eq_div_vertical (P : Parameters) (n : ℕ) (u r : ℝ) :
    continuumProbeTilt P n u r = r / probeVerticalScale P n u := by
  simp only [continuumProbeTilt, probeVerticalScale, Nat.cast_add, Nat.cast_one]

theorem variance_mul_probeTimeScale (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    rowVariance ((P.weights.c / P.weights.b) ^ 2) u * probeTimeScale P n u =
      2 * probeVerticalScale P n u ^ 2 := by
  unfold probeTimeScale probeVerticalScale
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hp : N ^ (2 / 3 : ℝ) = (N ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
    rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_mul_natCast hN]
  rw [hp, mul_pow, ← mul_assoc, (arcticPhase_scales P hu).1, mul_assoc]

private theorem tendsto_systemSize {n : ℕ → ℕ} (hN : Tendsto n atTop atTop) :
    Tendsto (fun j => ((n j + 1 : ℕ) : ℝ)) atTop atTop := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    tendsto_atTop_add_const_right _ (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hN)

private theorem tendsto_pos_times_atTop {f g : ℕ → ℝ} {a : ℝ}
    (ha : 0 < a) (hf : Tendsto f atTop (𝓝 a)) (hg₀ : ∀ j, 0 ≤ g j)
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun j => f j * g j) atTop atTop := by
  apply tendsto_atTop_mono' _ ?_ (hg.const_mul_atTop (half_pos ha))
  have h : ∀ᶠ j in atTop, a / 2 ≤ f j := hf (Ici_mem_nhds (by linarith only [ha]))
  filter_upwards [h] with j hj
  exact mul_le_mul_of_nonneg_right hj (hg₀ j)

theorem tendsto_probe_scales (P : Parameters) (n : ℕ → ℕ) (hN : Tendsto n atTop atTop)
    (u : ℕ → ℝ) {v : ℝ} (hv : 0 < v) (hV : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => probeVerticalScale P (n j) (u j)) atTop atTop ∧
    Tendsto (fun j => probeTimeScale P (n j) (u j)) atTop atTop ∧
    Tendsto (fun j => probeTimeScale P (n j) (u j) / ((n j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  let J (j : ℕ) : ℝ := ((n j + 1 : ℕ) : ℝ)
  have hJ : Tendsto J atTop atTop := tendsto_systemSize hN
  have hχ := (continuousAt_arcticPhaseScale P hv).tendsto.comp hV
  have hτ := (continuousAt_arcticTimeScale P hv).tendsto.comp hV
  have hχ₀ := arcticPhaseScale_pos P hv
  have hτ₀ := arcticTimeScale_pos P hv
  have hQ' : Tendsto (fun j => J j ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hJ
  have hH' : Tendsto (fun j => J j ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hJ
  refine ⟨tendsto_pos_times_atTop hχ₀ hχ (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hQ',
    tendsto_pos_times_atTop hτ₀ hτ (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hH', ?_⟩
  have hInv : Tendsto (fun j => J j ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hJ
  have h := hτ.mul hInv
  rw [mul_zero] at h
  refine h.congr fun j => ?_
  change arcticTimeScale P (u j) * J j ^ (-(1 / 3) : ℝ) =
    arcticTimeScale P (u j) * J j ^ (2 / 3 : ℝ) / J j
  have hJ₀ : 0 < J j := by unfold J; positivity
  have he : J j ^ (2 / 3 : ℝ) / J j = J j ^ (-(1 / 3) : ℝ) := by
    simpa only [Real.rpow_one, show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num] using
      (Real.rpow_sub hJ₀ (2 / 3) 1).symm
  rw [mul_div_assoc, he]

theorem tendsto_arcticProbeAnchor_offset (P : Parameters) (n : ℕ → ℕ) (u : ℕ → ℝ)
    (hu : ∀ j, 0 < u j)
    {H : ℕ → ℝ} (hH₀ : ∀ j, 0 < H j) (hH : Tendsto H atTop atTop) :
    Tendsto (fun j => (probeRowCenter P (n j) (u j) - (arcticProbeAnchor P (n j) (hu j)).val) / H j)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hH) (fun j => ?_) (fun j => ?_)
  · exact div_nonneg (arcticProbeAnchor_offset_mem P _ (hu j)).1 (hH₀ j).le
  · exact (div_le_div_of_nonneg_right (arcticProbeAnchor_offset_mem P _ (hu j)).2 (hH₀ j).le).trans_eq (one_div _)

theorem tendsto_arcticProbeAnchor_fraction (P : Parameters) (n : ℕ → ℕ)
    (hN : Tendsto n atTop atTop) (u : ℕ → ℝ) (hu : ∀ j, 0 < u j)
    {v : ℝ} (hv : 0 < v) (hV : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => ((arcticProbeAnchor P (n j) (hu j)).val : ℝ) / ((n j + 1 : ℕ) : ℝ))
      atTop (𝓝 (curveHeightAtTilt P v)) := by
  have hY := (analyticAt_curveHeightAtTilt P hv).continuousAt.tendsto.comp hV
  have hA := tendsto_arcticProbeAnchor_offset P n u hu (fun j => by positivity) (tendsto_systemSize hN)
  have h := hY.sub hA
  rw [sub_zero] at h
  refine h.congr fun j => ?_
  simp only [Function.comp_apply]
  unfold probeRowCenter
  have hN₀ : ((n j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hN₀]
  ring

end

end SixVertexJams.Probe
