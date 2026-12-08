import AggarwalHuang.TallPreliminaryExponents
import AggarwalHuang.TallPreliminaryHeightGeometry

/-!
# Absorbing the three errors in Proposition 13.2
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

private theorem rpow_ratio_tendsto_zero {p q : ℝ} (h : p < q) :
    Tendsto (fun L : ℝ => L^p/L^q) atTop (𝓝 0) := by
  have hD : Tendsto (fun L : ℝ => L^(p-q)) atTop (𝓝 0) := by
    rw [show p-q=-(q-p) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr h)
  apply hD.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact Real.rpow_sub hL p q

private theorem preliminary_log_term_small {B α q : ℝ} (hB : 0 < B)
    (hExp : α-1/4 < q) :
    Tendsto (fun L : ℝ => L^(3/4:ℝ)*tallPreliminaryContraction B L α*
      (Real.log (tallPreliminaryContraction B L α))^2/L^q) atTop (𝓝 0) := by
  have hP : α-1/4-q < 0 := by linarith only [hExp]
  have hPower : Tendsto (fun L : ℝ => L^(α-1/4-q)) atTop (𝓝 0) := by
    rw [show α-1/4-q=-(q-(α-1/4)) by ring]
    exact tendsto_rpow_neg_atTop (by linarith only [hExp])
  have hLog := isLittleO_log_rpow_atTop (show 0 < -(α-1/4-q)/4 by linarith only [hP])
  have hLogBound : ∀ᶠ L : ℝ in atTop,
      |Real.log L| ≤ L^(-(α-1/4-q)/4) := by
    filter_upwards [hLog.def (by norm_num : (0:ℝ)<1),eventually_gt_atTop (0:ℝ)] with L h hL
    simpa [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL _)] using h
  have hFinal : ∀ᶠ L : ℝ in atTop, 0 ≤
      L^(3/4:ℝ)*tallPreliminaryContraction B L α*
        (Real.log (tallPreliminaryContraction B L α))^2/L^q := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    unfold tallPreliminaryContraction
    positivity
  have hBound : ∀ᶠ L : ℝ in atTop,
      L^(3/4:ℝ)*tallPreliminaryContraction B L α*
        (Real.log (tallPreliminaryContraction B L α))^2/L^q ≤
        4*B*(Real.log (2*B))^2*L^(α-1/4-q) +
          4*B*(α-1)^2*L^((α-1/4-q)/2) := by
    filter_upwards [hLogBound,eventually_gt_atTop (0:ℝ)] with L hLog hL
    have hL₀ := hL.le
    have hB₂ : 0 < 2*B := by positivity
    have hLogEq : Real.log (tallPreliminaryContraction B L α) =
        Real.log (2*B)+(α-1)*Real.log L := by
      rw [tallPreliminaryContraction,Real.log_mul hB₂.ne' (Real.rpow_pos_of_pos hL _).ne',
        Real.log_rpow hL]
    have hSquare : (Real.log (tallPreliminaryContraction B L α))^2 ≤
        2*(Real.log (2*B))^2+2*(α-1)^2*(L^(-(α-1/4-q)/4))^2 := by
      rw [hLogEq]
      have h := pow_le_pow_left₀ (abs_nonneg _) hLog 2
      rw [sq_abs] at h
      nlinarith only [sq_nonneg (Real.log (2*B)-(α-1)*Real.log L),
        mul_le_mul_of_nonneg_left h (sq_nonneg (α-1))]
    have hTerm : L^(3/4:ℝ)*tallPreliminaryContraction B L α/L^q =
        2*B*L^(α-1/4-q) := by
      unfold tallPreliminaryContraction
      rw [show L^(3/4:ℝ)*(2*B*L^(α-1))=2*B*(L^(3/4:ℝ)*L^(α-1)) by ring,
        ← Real.rpow_add hL,mul_div_assoc,← Real.rpow_sub hL]
      congr 1
      ring
    rw [div_eq_mul_inv,show L^(3/4:ℝ)*tallPreliminaryContraction B L α*
      (Real.log (tallPreliminaryContraction B L α))^2*(L^q)⁻¹ =
        (L^(3/4:ℝ)*tallPreliminaryContraction B L α/L^q)*
          (Real.log (tallPreliminaryContraction B L α))^2 by ring,hTerm]
    refine (mul_le_mul_of_nonneg_left hSquare (by positivity : 0 ≤ 2*B*L^(α-1/4-q))).trans_eq ?_
    rw [← Real.rpow_mul_natCast hL₀,show -(α-1/4-q)/4*(2:ℕ)=-(α-1/4-q)/2 by push_cast; ring,
      mul_add]
    have hPowerEq : L^(α-1/4-q)*L^(-(α-1/4-q)/2)=L^((α-1/4-q)/2) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
    calc
      _ = 4*B*(Real.log (2*B))^2*L^(α-1/4-q)+
          4*B*(α-1)^2*(L^(α-1/4-q)*L^(-(α-1/4-q)/2)) := by ring
      _ = _ := by rw [hPowerEq]
  have hHalf : Tendsto (fun L : ℝ => L^((α-1/4-q)/2)) atTop (𝓝 0) := by
    rw [show (α-1/4-q)/2=-(-(α-1/4-q)/2) by ring]
    exact tendsto_rpow_neg_atTop (by linarith only [hP])
  have hUpper : Tendsto (fun L : ℝ =>
      4*B*(Real.log (2*B))^2*L^(α-1/4-q) +
      4*B*(α-1)^2*L^((α-1/4-q)/2)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (hPower.const_mul _).add (hHalf.const_mul _)
  exact squeeze_zero' hFinal hBound hUpper

/-- All error terms in the uncompression estimate are eventually below
the one-step target exponent, including arbitrary fixed constants. -/
theorem tallPreliminary_step_error_absorbed_with_rank_factor_and_decrement (F Δ : ℝ)
    (hΔ : Δ ≤ 1/200) {B R α β : ℝ} (hB : 0 < B)
    (hα : 2*β-9/10 ≤ α) (hMax : α ≤ 9/10) :
    ∀ᶠ L : ℝ in atTop,
      let θ := tallPreliminaryContraction B L α
      let d := tallPreliminaryScaleExponent α β
      2*((8*R^2+B)*tallPreliminaryTimeError L β θ)+
        2*θ*B*(1+F*L^d) ≤ (L^d)^(α-Δ) := by
  let d := tallPreliminaryScaleExponent α β
  let q := d*(α-Δ)
  have hd := tallPreliminaryScaleExponent_bounds hα
  have hMargin := tallPreliminary_error_exponent_le hα hMax
  have hExp : tallPreliminaryErrorExponent α β < q := by
    dsimp only [q]
    have h := mul_nonneg (show 0 ≤ d from (by norm_num : (0:ℝ)≤3/4).trans hd.1)
      (sub_nonneg.mpr hΔ)
    dsimp only [d] at h
    nlinarith only [h,hMargin]
  have hLog := preliminary_log_term_small hB
    ((le_max_left .. : α-1/4 ≤ tallPreliminaryErrorExponent α β).trans_lt hExp)
  have hRoot : Tendsto (fun L : ℝ => L^β*
      Real.sqrt (tallPreliminaryContraction B L α)/L^q) atTop (𝓝 0) := by
    have hP := (rpow_ratio_tendsto_zero
      ((le_max_right .. : β+(α-1)/2 ≤ tallPreliminaryErrorExponent α β).trans_lt hExp)).const_mul
        (Real.sqrt (2*B))
    have hP0 := hP
    simp only [mul_zero] at hP0
    apply hP0.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [tallPreliminaryContraction,Real.sqrt_mul (by positivity : 0 ≤ 2*B),
      Real.sqrt_eq_rpow (L^(α-1)),← Real.rpow_mul hL.le]
    rw [show (α-1)*(1/2)=(α-1)/2 by ring,Real.rpow_add hL β ((α-1)/2)]
    ring
  have hRank : Tendsto (fun L : ℝ => 2*tallPreliminaryContraction B L α*B*(1+F*L^d)/L^q)
      atTop (𝓝 0) := by
    have h1 : α-1 < q := by
      exact (show α-1 ≤ α-1/4 by linarith only []).trans_lt
        ((le_max_left .. : α-1/4 ≤ tallPreliminaryErrorExponent α β).trans_lt hExp)
    have h2 : α-1+d < q := by rw [tallPreliminary_rank_error_eq]; exact hExp
    have h := ((rpow_ratio_tendsto_zero h1).add ((rpow_ratio_tendsto_zero h2).const_mul F)).const_mul (4*B^2)
    simp only [zero_add,mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [Real.rpow_add hL (α-1) d]
    unfold tallPreliminaryContraction
    ring
  have hSum : Tendsto (fun L : ℝ =>
      (2*((8*R^2+B)*tallPreliminaryTimeError L β (tallPreliminaryContraction B L α))+
        2*tallPreliminaryContraction B L α*B*(1+F*L^d))/L^q) atTop (𝓝 0) := by
    have h := ((hLog.add hRoot).const_mul (2*(8*R^2+B))).add hRank
    simp only [zero_add,mul_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun L => by unfold tallPreliminaryTimeError; ring
  filter_upwards [hSum.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_gt_atTop (0:ℝ)] with L hBound hL
  change _ ≤ (L^d)^(α-Δ)
  rw [← Real.rpow_mul hL.le]
  exact ((div_lt_one (Real.rpow_pos_of_pos hL q)).mp hBound).le

/-- The one-step exponent decrement in Proposition 13.2, with the
ceiling factor made explicit. -/
theorem tallPreliminary_step_error_absorbed_with_rank_factor (F : ℝ) {B R α β : ℝ}
    (hB : 0 < B) (hα : 2*β-9/10 ≤ α) (hMax : α ≤ 9/10) :
    ∀ᶠ L : ℝ in atTop,
      let θ := tallPreliminaryContraction B L α
      let d := tallPreliminaryScaleExponent α β
      2*((8*R^2+B)*tallPreliminaryTimeError L β θ)+
        2*θ*B*(1+F*L^d) ≤ (L^d)^(α-1/250) :=
  tallPreliminary_step_error_absorbed_with_rank_factor_and_decrement F (1/250)
    (by norm_num) hB hα hMax

/-- The unrounded specialization used in the deterministic estimate. -/
theorem tallPreliminary_step_error_absorbed {B R α β : ℝ} (hB : 0 < B)
    (hα : 2*β-9/10 ≤ α) (hMax : α ≤ 9/10) :
    ∀ᶠ L : ℝ in atTop,
      let θ := tallPreliminaryContraction B L α
      let d := tallPreliminaryScaleExponent α β
      2*((8*R^2+B)*tallPreliminaryTimeError L β θ)+
        2*θ*B*(1+L^d) ≤ (L^d)^(α-1/250) := by
  simpa only [one_mul] using tallPreliminary_step_error_absorbed_with_rank_factor 1 hB hα hMax

end
end AggarwalHuang
