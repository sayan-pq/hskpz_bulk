import AggarwalHuang.DysonMixedSteepSourceRadius

/-! # True source data bound the scaled distances in the exponential cut -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem small_shift_mul_radius_le_phase_quarter {P δ s D : ℝ}
    (hP : 2 ≤ P) (hδ : 0 ≤ δ) (hδMax : δ ≤ P/(10000*P^10)) (hs : 0 ≤ s)
    (hD : D ≤ 512*P^3+s+6*P) : δ*D ≤ 1+s/4 := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : P^2 ≤ P^10 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP4 : P^4 ≤ P^10 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP10 : P ≤ P^10 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 10 by norm_num)
  have hDen : 0 < 10000*P^10 := by positivity
  have hQuarter : δ ≤ 1/4 := hδMax.trans ((div_le_iff₀ hDen).mpr (by nlinarith only [hP10,hP0]))
  have hBase : δ*(512*P^3+6*P) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hδMax (by positivity : 0 ≤ 512*P^3+6*P)
    refine h.trans ?_
    rw [show P/(10000*P^10)*(512*P^3+6*P)=(512*P^4+6*P^2)/(10000*P^10) by ring]
    apply (div_le_one hDen).mpr
    nlinarith only [hP2,hP4,pow_nonneg hP0.le 10]
  have hTotal := mul_le_mul_of_nonneg_left hD hδ
  have hS := mul_le_mul_of_nonneg_right hQuarter hs
  nlinarith only [hBase,hTotal,hS]

theorem dyson_exponential_cut_scaled_distances_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r q₀ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hOrder : b ≤ a)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hq₀ : 0 ≤ q₀) (hq₀P : q₀ ≤ (P^2)⁻¹)
    {w v z₀ : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a-(q:ℂ))
    (hV : finiteDysonPhase t b x v=dysonCriticalPhase x ht b+(r:ℂ))
    (hZ₀ : finiteDysonPhase t a x z₀=dysonCriticalPhase x ht a+(q₀:ℂ)) :
    let δ := (a-b)/t
    δ*‖w-z₀‖ ≤ 1+(q+r)/4 ∧ δ*‖w-conj z₀‖ ≤ 1+(q+r)/4 ∧
      δ*‖v-z₀‖ ≤ 1+(q+r)/4 ∧ δ*‖v-conj z₀‖ ≤ 1+(q+r)/4 := by
  intro δ
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hOrder) ht.le
  have hδMax : δ ≤ P/(10000*P^10) := by
    have h := mul_le_mul hShift hInv (inv_nonneg.mpr ht.le) (by positivity : 0 ≤ (10000*P^10)⁻¹)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hOrder),δ,div_eq_mul_inv,mul_comm] using h
  let B := dysonMixedSourceRadius x ht a b A
  have hRadius : B ≤ 256*P^3 := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂
    hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hT hInv hA hAP hX ha hb
  obtain ⟨hWN,hVN⟩ := norm_mixed_steep_pair_le_source_radius (σ:= -1) x ht hA hX hq hr
    (by norm_num) (by rw [hW];push_cast;ring) (by rw [hV];push_cast;ring)
  have hZN := norm_steep_point_le_source_radius (σ:=1) x ht hA hX hq₀ (by norm_num)
    (by simpa only [one_mul] using hZ₀)
  have hBa : dysonPhasePairRadiusBase (m+1) t a A (dysonCriticalPhase x ht a) ≤ B := le_max_left _ _
  have hq₀1 : q₀ ≤ 1 := hq₀P.trans (inv_le_one_of_one_le₀ (by nlinarith only [hP,sq_nonneg (P-2)]))
  have hZN' : ‖z₀‖ ≤ B+1 := by linarith only [hZN,hBa,hq₀1]
  have hD (y : ℂ) (hy : ‖y‖ ≤ B+(q+r)) :
      δ*‖y-z₀‖ ≤ 1+(q+r)/4 ∧ δ*‖y-conj z₀‖ ≤ 1+(q+r)/4 := by
    constructor
    · apply small_shift_mul_radius_le_phase_quarter hP hδ hδMax (add_nonneg hq hr)
      have h := norm_sub_le y z₀
      nlinarith only [h,hy,hZN',hRadius,hP1]
    · apply small_shift_mul_radius_le_phase_quarter hP hδ hδMax (add_nonneg hq hr)
      have h := norm_sub_le y (conj z₀)
      rw [Complex.norm_conj] at h
      nlinarith only [h,hy,hZN',hRadius,hP1]
  exact ⟨(hD w hWN).1,(hD w hWN).2,(hD v hVN).1,(hD v hVN).2⟩

end
end AggarwalHuang
