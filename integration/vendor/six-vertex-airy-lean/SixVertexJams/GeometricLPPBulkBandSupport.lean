import SixVertexJams.GeometricSchurExitFront
import SixVertexJams.GeometricPNGJointCDF
import SixVertexJams.GeometricGapBandComparison

/-! # Exact height thresholds for the bulk geometric Fredholm bands -/

namespace SixVertexJams.GeometricLPP

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

/-- Rounding the curved score at a real threshold gives its raw integer threshold. -/
theorem curvedScore_le_iff_floor {t ε center : ℝ} (hε : 0 < ε) (y : ℤ) :
    ((y : ℝ)-center)*ε ≤ t ↔ y ≤ ⌊t/ε+center⌋ := by
  rw [Int.le_floor, ← sub_le_iff_le_add, le_div_iff₀ hε]

lemma pngBandHeight_eq_floor (a ε center : ℝ) (k : ℕ) :
    pngBandHeight a ε center k = ⌊a/ε+center⌋+1+(k : ℤ) := by
  unfold pngBandHeight
  ring

/-- Every height in a band is positive once the bulk midpoint has grown
on its edge scaling. Positivity ensures that the signed vacuum does not
create additional marks. -/
theorem eventually_pngBandHeight_pos {a t β : ℝ} (ha : 0 < a) (ha' : a < 1)
    (ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N) (he : Tendsto ε atTop (𝓝 0))
    (p q : ℕ → ℕ)
    (hm : Tendsto (fun N => pngEndpointMid (p N) (q N) * ε N^3)
      atTop (𝓝 (pngCubicConstant a)⁻¹)) :
    ∀ᶠ N in atTop, ∀ k : ℕ,
      0 < pngBandHeight β (ε N) (pngCurvedCenter a (ε N) t (p N) (q N)) k := by
  let f (N : ℕ) := β/ε N + pngCurvedCenter a (ε N) t (p N) (q N)
  have hF (N : ℕ) : f N * ε N^3 =
      pngHeightConstant a*(pngEndpointMid (p N) (q N)*ε N^3)+(β-t^2)*ε N^2 := by
    unfold f pngCurvedCenter
    field_simp [(hε N).ne']
    <;> ring
  have hT : Tendsto (fun N => f N * ε N^3) atTop
      (𝓝 (pngHeightConstant a*(pngCubicConstant a)⁻¹)) := by
    simp_rw [hF]
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero,add_zero] using
      (hm.const_mul (pngHeightConstant a)).add ((he.pow 2).const_mul (β-t^2))
  have hA : 0 < pngHeightConstant a := div_pos (mul_pos (by norm_num) ha) (sub_pos.mpr ha')
  have hV : 0 < pngHeightConstant a*(pngCubicConstant a)⁻¹ :=
    mul_pos hA (inv_pos.mpr (pngCubicConstant_pos ha ha'))
  filter_upwards [hT.eventually (lt_mem_nhds hV)] with N hN
  have hf : 0 < f N := by
    by_contra! hn
    exact hN.not_ge (mul_nonpos_of_nonpos_of_nonneg hn (pow_nonneg (hε N).le _))
  intro k
  rw [pngBandHeight_eq_floor]
  have hfl : (0 : ℤ) ≤ ⌊f N⌋ := Int.le_floor.mpr (by simpa using hf.le)
  change 0 < ⌊f N⌋ + 1 + (k : ℤ)
  omega

theorem eventually_contour_admissible {a : ℝ} (ha' : a < 1) (ε : ℕ → ℝ)
    (he : Tendsto ε atTop (𝓝 0)) (c : ℝ) :
    ∀ᶠ N in atTop, a*Real.exp (ε N*c) < 1 := by
  have h := he.mul_const c
  rw [zero_mul] at h
  have hT := (Real.continuous_exp.continuousAt.tendsto.comp h).const_mul a
  simp only [Real.exp_zero,mul_one] at hT
  exact hT.eventually (gt_mem_nhds ha')

end

end SixVertexJams.GeometricLPP
