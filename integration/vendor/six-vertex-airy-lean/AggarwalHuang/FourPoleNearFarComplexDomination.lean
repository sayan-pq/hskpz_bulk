import AggarwalHuang.FourPoleNearFarDomination
import AggarwalHuang.ExponentialFarPhaseRadiusWeight

/-! # Complex near--far cycle domination and its actual exponential envelopes -/
namespace AggarwalHuang
open Complex
noncomputable section

private lemma fourPole_norm_bound_total (v₁ v₂ u₁ u₂ w₁ w₂ z₁ z₂ : ℂ) {M : ℝ}
    (hM : 0 ≤ M)
    (hGood : w₁-z₁ ≠ 0 → w₁-z₂ ≠ 0 → w₂-z₁ ≠ 0 → w₂-z₂ ≠ 0 →
      ‖v₁*v₂*u₁*u₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ ≤ M) :
    ‖v₁*v₂*u₁*u₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ ≤ M := by
  by_cases hDen : (w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂)=0
  · simpa only [hDen,div_zero,norm_zero] using hM
  · apply hGood
    all_goals intro h;apply hDen;simp only [h,zero_mul,mul_zero]

theorem norm_fourPole_three_local_le
    (v₁ v₂ u₁ u₂ w₁ w₂ z₁ z₂ : ℂ) {r S L : ℝ}
    (hr : 0 < r) (hS : 0 < S) (hL : 0 ≤ L)
    (hv₁ : ‖v₁‖ ≤ 3) (hv₂ : ‖v₂‖ ≤ 3) (hu₁ : ‖u₁‖ ≤ 3)
    (h12 : r*S*‖v₁‖*‖u₂‖/‖w₁-z₂‖^2 ≤ L^2)
    (h22 : r*S*‖v₂‖*‖u₂‖/‖w₂-z₂‖^2 ≤ L^2) :
    ‖v₁*v₂*u₁*u₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ ≤
      (9*L^2/(r*S))*(‖z₁-w₁‖⁻¹*‖z₁-w₂‖⁻¹) := by
  apply fourPole_norm_bound_total v₁ v₂ u₁ u₂ w₁ w₂ z₁ z₂ (by positivity)
  intro h11Ne h12Ne h21Ne h22Ne
  have ha := norm_pos_iff.mpr h11Ne
  have hb := norm_pos_iff.mpr h12Ne
  have hc := norm_pos_iff.mpr h21Ne
  have hd := norm_pos_iff.mpr h22Ne
  have h := fourPole_three_local_bound (norm_nonneg v₁) (norm_nonneg v₂) (norm_nonneg u₁) (norm_nonneg u₂)
    ha hb hc hd hr hS hL (by norm_num : (0:ℝ) ≤ 3) hv₁ hv₂ hu₁
    ((div_le_iff₀ (sq_pos_of_pos hb)).mp h12) ((div_le_iff₀ (sq_pos_of_pos hd)).mp h22)
  simp only [norm_div,norm_mul] at ⊢
  refine h.trans_eq ?_
  rw [norm_sub_rev z₁ w₁,norm_sub_rev z₁ w₂]
  norm_num only [show (3:ℝ)^2=9 by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem norm_fourPole_two_adjacent_local_le
    (v₁ v₂ u₁ u₂ w₁ w₂ z₁ z₂ : ℂ) {r S2 S4 L : ℝ}
    (hr : 0 < r) (hS2 : 0 < S2) (hS4 : 0 < S4) (hL : 0 ≤ L)
    (hv₁ : ‖v₁‖ ≤ 3) (hu₁ : ‖u₁‖ ≤ 3)
    (h12 : r*S4*‖v₁‖*‖u₂‖/‖w₁-z₂‖^2 ≤ L^2)
    (h21 : S2*r*‖v₂‖*‖u₁‖/‖w₂-z₁‖^2 ≤ L^2)
    (h22 : S2*S4*‖v₂‖*‖u₂‖/‖w₂-z₂‖^2 ≤ L^2) :
    ‖v₁*v₂*u₁*u₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ ≤
      (3*L^3/(r*S2*S4))*‖w₁-z₁‖⁻¹ := by
  apply fourPole_norm_bound_total v₁ v₂ u₁ u₂ w₁ w₂ z₁ z₂ (by positivity)
  intro h11Ne h12Ne h21Ne h22Ne
  have ha := norm_pos_iff.mpr h11Ne
  have hb := norm_pos_iff.mpr h12Ne
  have hc := norm_pos_iff.mpr h21Ne
  have hd := norm_pos_iff.mpr h22Ne
  have h := fourPole_two_adjacent_local_bound (norm_nonneg v₁) (norm_nonneg v₂) (norm_nonneg u₁) (norm_nonneg u₂)
    ha hb hc hd hr hS2 hS4 hL (by norm_num : (0:ℝ) ≤ 3) hv₁ hu₁
    ((div_le_iff₀ (sq_pos_of_pos hb)).mp h12) ((div_le_iff₀ (sq_pos_of_pos hc)).mp h21)
    ((div_le_iff₀ (sq_pos_of_pos hd)).mp h22)
  simp only [norm_div,norm_mul] at ⊢
  refine h.trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem norm_weighted_fourPole_three_local_le
    (E v₁ v₂ u₁ u₂ w₁ w₂ z₁ z₂ : ℂ) {r q C : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hC : 1 ≤ C)
    (hv₁ : ‖v₁‖ ≤ 3) (hv₂ : ‖v₂‖ ≤ 3) (hu₁ : ‖u₁‖ ≤ 3)
    (h12 : r*dysonBandPhaseInverseRadius q*‖v₁‖*‖u₂‖/‖w₁-z₂‖^2 ≤ (4*C*(1+q))^2)
    (h22 : r*dysonBandPhaseInverseRadius q*‖v₂‖*‖u₂‖/‖w₂-z₂‖^2 ≤ (4*C*(1+q))^2)
    (hE : ‖E‖ ≤ Real.exp (-q)) :
    ‖E*(v₁*v₂*u₁*u₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂)))‖ ≤
      (36*(4*C)^4/r)*(‖z₁-w₁‖⁻¹*‖z₁-w₂‖⁻¹)*exponentialQuarticPoleWeight q := by
  let L := 4*C*(1+q)
  let S := dysonBandPhaseInverseRadius q
  let I := ‖z₁-w₁‖⁻¹*‖z₁-w₂‖⁻¹
  have hS : 0 < S := dysonBandPhaseInverseRadius_pos hq
  have hL1 : 1 ≤ L := by
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    dsimp only [L]
    nlinarith only [hC,hq,mul_nonneg hC0 hq.le]
  have h24 : L^2 ≤ L^4 := by
    have h2 : 1 ≤ L^2 := one_le_pow₀ hL1
    nlinarith only [h2,sq_nonneg (L^2-1)]
  have hRaw := norm_fourPole_three_local_le v₁ v₂ u₁ u₂ w₁ w₂ z₁ z₂ hr hS
    (zero_le_one.trans hL1) hv₁ hv₂ hu₁ h12 h22
  have hBase := mul_le_mul hE hRaw (norm_nonneg _) (Real.exp_nonneg (-q))
  have hScalar : ‖E*(v₁*v₂*u₁*u₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂)))‖ ≤
      (9/r*I)*(Real.exp (-q)*L^2/S) := by
    rw [norm_mul]
    convert hBase using 1
    dsimp only [I]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hPow : Real.exp (-q)*L^2/S ≤ Real.exp (-q)*L^4/S :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h24 (Real.exp_nonneg _)) hS.le
  have hEnvelope := far_phase_radius_quartic_one_envelope (C := C) hq
  calc
    _ ≤ (9/r*I)*(Real.exp (-q)*L^2/S) := hScalar
    _ ≤ (9/r*I)*(Real.exp (-q)*L^4/S) := mul_le_mul_of_nonneg_left hPow (by dsimp only [I];positivity)
    _ ≤ (9/r*I)*(4*(4*C)^4*exponentialQuarticPoleWeight q) :=
      mul_le_mul_of_nonneg_left hEnvelope (by dsimp only [I];positivity)
    _ = _ := by dsimp only [I];ring

theorem norm_weighted_fourPole_two_adjacent_local_le
    (E v₁ v₂ u₁ u₂ w₁ w₂ z₁ z₂ : ℂ) {r q s C : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) (hC : 1 ≤ C)
    (hv₁ : ‖v₁‖ ≤ 3) (hu₁ : ‖u₁‖ ≤ 3)
    (h12 : r*dysonBandPhaseInverseRadius s*‖v₁‖*‖u₂‖/‖w₁-z₂‖^2 ≤ (8*C*(1+q)*(1+s))^2)
    (h21 : dysonBandPhaseInverseRadius q*r*‖v₂‖*‖u₁‖/‖w₂-z₁‖^2 ≤ (8*C*(1+q)*(1+s))^2)
    (h22 : dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius s*‖v₂‖*‖u₂‖/‖w₂-z₂‖^2 ≤ (8*C*(1+q)*(1+s))^2)
    (hE : ‖E‖ ≤ Real.exp (-(q+s))) :
    ‖E*(v₁*v₂*u₁*u₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂)))‖ ≤
      (48*(8*C)^4/r)*‖w₁-z₁‖⁻¹*exponentialQuarticPoleWeight q*exponentialQuarticPoleWeight s := by
  let L := 8*C*(1+q)*(1+s)
  let S2 := dysonBandPhaseInverseRadius q
  let S4 := dysonBandPhaseInverseRadius s
  let I := ‖w₁-z₁‖⁻¹
  have hS2 : 0 < S2 := dysonBandPhaseInverseRadius_pos hq
  have hS4 : 0 < S4 := dysonBandPhaseInverseRadius_pos hs
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · nlinarith only [hC]
      · linarith only [hq]
    · linarith only [hs]
  have h34 : L^3 ≤ L^4 := pow_le_pow_right₀ hL1 (by decide : 3 ≤ 4)
  have hRaw := norm_fourPole_two_adjacent_local_le v₁ v₂ u₁ u₂ w₁ w₂ z₁ z₂ hr hS2 hS4
    (zero_le_one.trans hL1) hv₁ hu₁ h12 h21 h22
  have hBase := mul_le_mul hE hRaw (norm_nonneg _) (Real.exp_nonneg (-(q+s)))
  have hScalar : ‖E*(v₁*v₂*u₁*u₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂)))‖ ≤
      (3/r*I)*(Real.exp (-(q+s))*L^3/(S2*S4)) := by
    rw [norm_mul]
    convert hBase using 1
    dsimp only [I]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hPow : Real.exp (-(q+s))*L^3/(S2*S4) ≤ Real.exp (-(q+s))*L^4/(S2*S4) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h34 (Real.exp_nonneg _)) (mul_pos hS2 hS4).le
  have hEnvelope := far_phase_radius_quartic_two_envelope (C := 2*C) hq hs
  have hEnvelope' : Real.exp (-(q+s))*L^4/(S2*S4) ≤
      16*(8*C)^4*exponentialQuarticPoleWeight q*exponentialQuarticPoleWeight s := by
    convert hEnvelope using 1 <;> (try dsimp only [L,S2,S4]) <;> ring
  calc
    _ ≤ (3/r*I)*(Real.exp (-(q+s))*L^3/(S2*S4)) := hScalar
    _ ≤ (3/r*I)*(Real.exp (-(q+s))*L^4/(S2*S4)) := mul_le_mul_of_nonneg_left hPow (by dsimp only [I];positivity)
    _ ≤ (3/r*I)*(16*(8*C)^4*exponentialQuarticPoleWeight q*exponentialQuarticPoleWeight s) :=
      mul_le_mul_of_nonneg_left hEnvelope' (by dsimp only [I];positivity)
    _ = _ := by dsimp only [I];ring

end
end AggarwalHuang
