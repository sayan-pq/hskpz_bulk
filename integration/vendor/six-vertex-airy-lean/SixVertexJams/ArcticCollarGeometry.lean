import SixVertexJams.ArcticCollarBounds
import SixVertexJams.ArcticRoundedBlocks
import SixVertexJams.ArcticEndpointCapacity
import SixVertexJams.CollarAcceptanceLimit

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe RowBridge
open scoped Topology

noncomputable section

theorem arcticBlockIntercept_grid (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) (r : ℕ) :
    arcticBlockIntercept P n u r =
      (n + 1 : ℝ) * curveAbscissaAtTilt P u +
      stepMean P.weights u * (probeTimeScale P n u * arcticGridTime P n u r) - 1 := by
  have hr := arcticRowTime_grid P n hu r
  unfold arcticRowTime at hr
  simp only [arcticBlockIntercept, arcticReferenceIntercept]
  rw [show probeTimeScale P n u * arcticGridTime P n u r = (r : ℝ) - probeRowCenter P n u by linarith only [hr]]
  ring

theorem arcticBlockIntercept_endRow (P : Parameters) {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    (u : ℝ) : arcticBlockIntercept P n u B.firstRow + stepMean P.weights u * d =
      arcticBlockIntercept P n u B.endRow := by
  unfold arcticBlockIntercept Resampling.Block.endRow
  push_cast
  ring

/-- The lowered reference endpoints used for collar acceptance fit inside
the left column boundary throughout every fixed bounded clock window. -/
theorem eventually_arcticBlock_room (P : Parameters) {u₀ u₁ T c : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hT : 0 ≤ T) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁, ∀ r : ℕ, |arcticGridTime P n u r| ≤ T →
      0 ≤ arcticBlockIntercept P n u r + probeVerticalScale P n u * c := by
  obtain ⟨δ, hδ, hA⟩ := exists_arcticAbscissa_compact_margin P hu₀ hU
  obtain ⟨α, hα, β, hβ, hSpeed⟩ := exists_stepMean_compact_margin P hu₀ hU
  let L := β * T + |c| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let e := δ / L
  have he : 0 < e := div_pos hδ hL
  have heL : e * L = δ := div_mul_cancel₀ _ hL.ne'
  have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  filter_upwards [eventually_arctic_small_scales P hu₀ hU he,
    (tendsto_inv_atTop_zero.comp hN).eventually_lt_const he] with n hn hInv
  intro u hu r hr
  let N := (n + 1 : ℝ)
  let H := probeTimeScale P n u
  let Q := probeVerticalScale P n u
  let v := stepMean P.weights u
  let z := arcticGridTime P n u r
  have hu' := hu₀.trans_le hu.1
  have hN₀ : 0 < N := by dsimp [N]; positivity
  have hP := hn u hu
  have hH := probeTimeScale_pos P n hu'
  have hQ := probeVerticalScale_pos P n hu'
  have hHN := (div_le_iff₀ hN₀).mp hP.1.le
  have hQN := (div_le_iff₀ hN₀).mp hP.2.1.le
  have hOne : 1 ≤ e * N := (div_le_iff₀ hN₀).mp (by simpa only [one_div] using hInv.le)
  obtain ⟨hs₀, hs₁⟩ := hSpeed u hu
  have hv₀ : 0 ≤ v := by change 2 * α ≤ v at hs₀; linarith only [hs₀, hα]
  have hvB : v ≤ β := by change v + α ≤ β at hs₁; linarith only [hs₁, hα]
  have hTz : |v * (H * z)| ≤ (β * T) * (e * N) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv₀, abs_of_pos hH]
    calc
      _ ≤ β * (H * T) := mul_le_mul hvB (mul_le_mul_of_nonneg_left hr hH.le)
        (mul_nonneg hH.le (abs_nonneg _)) hβ.le
      _ ≤ (β * T) * (e * N) := by
        convert mul_le_mul_of_nonneg_left hHN (mul_nonneg hβ.le hT) using 1
        ring
  have hCz : |Q * c| ≤ |c| * (e * N) := by
    rw [abs_mul, abs_of_pos hQ, mul_comm |c|]
    exact mul_le_mul_of_nonneg_right hQN (abs_nonneg _)
  have hLo := mul_le_mul_of_nonneg_left (hA u hu).1 hN₀.le
  rw [arcticBlockIntercept_grid P n hu' r]
  change 0 ≤ N * curveAbscissaAtTilt P u + v * (H * z) - 1 + Q * c
  have hId : L * (e * N) = δ * N := by rw [← mul_assoc, mul_comm L e, heL]
  dsimp only [L] at hId
  linarith only [hId, hLo, hOne, hTz, hCz, neg_le_abs (v * (H * z)), neg_le_abs (Q * c), mul_nonneg hδ.le hN₀.le]

/-- The normalized free middle bridge data chosen by an actual collar domain
retain their two bounding physical times. -/
theorem arcticCollar_middle_times {n m d : ℕ} (P : Parameters) (u : ℝ)
    (B : Resampling.Block (n + 1) m d) (J : CollarCut d) :
    let x := arcticGridTime P n u (B.absRow J.left)
    let y := arcticGridTime P n u (B.absRow J.right)
    y - x = (J.middleLength : ℝ) / probeTimeScale P n u := by
  simpa only [arcticMiddleBlock_firstRow, arcticMiddleBlock_endRow] using
    arcticBlockGridTime_duration P (arcticMiddleBlock B J) u

end

end SixVertexJams.WindowLowerTail
