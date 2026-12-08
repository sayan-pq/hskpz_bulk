import AggarwalHuang.FreeBridgeCorollary113CountMoments

/-!
# The paper's interior time interval and an enlarged profile constant

The interval `B⁻¹ ≤ t ≤ 1-B⁻¹` gives Brownian bridge variance at least
`(2*B)⁻¹`.  The endpoint profile is monotone under this enlargement of
the fixed constant.
-/

namespace AggarwalHuang

open Set

theorem paperBridgeTime_variance_bounds {B t : ℝ} (hB : 2 ≤ B)
    (ht : t ∈ Icc B⁻¹ (1-B⁻¹)) :
    (2*B)⁻¹ ≤ t*(1-t) ∧ t*(1-t) ≤ 2*B := by
  have hBPos : 0 < B := by linarith only [hB]
  have ha : 0 < B⁻¹ := inv_pos.mpr hBPos
  have haHalf : B⁻¹ ≤ (1/2:ℝ) := by
    simpa using (inv_le_inv₀ hBPos (by norm_num : (0:ℝ) < 2)).mpr hB
  have hFactor := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  have hLower : B⁻¹/2 ≤ t*(1-t) := by nlinarith only [hFactor,ha,haHalf]
  have hInv : (2*B)⁻¹=B⁻¹/2 := by field_simp
  rw [hInv]
  exact ⟨hLower,by nlinarith only [sq_nonneg (t-1/2),hB]⟩

theorem bridgeEndpointProfile_interval_mono {B B' r : ℝ}
    (hB : 0 < B) (hBB' : B ≤ B') (hr : 0 ≤ r) :
    Icc (-B-B*r) (B-r/B) ⊆ Icc (-B'-B'*r) (B'-r/B') := by
  intro z hz
  have hR := mul_le_mul_of_nonneg_right hBB' hr
  have hDiv : r/B' ≤ r/B := div_le_div_of_nonneg_left hr hB hBB'
  constructor <;> linarith only [hz.1,hz.2,hBB',hR,hDiv]

end AggarwalHuang
