import AggarwalHuang.DysonMixedSteepCommonCapGeometry

/-!
# Mixed steep logarithmic ratios with the local half-height bound

Replacing the global height scale by one half changes the two explicit
logarithmic prefactors by at most `log 2` each. This accommodates the
local inverse-Morse curve directly.
-/

namespace AggarwalHuang

open Complex

noncomputable section

theorem mixed_radius_log_prefactors_half_height_le {B t N H : ℝ}
    (hB : 0 < B) (ht : 0 < t) (hN : 0 ≤ N) (hH : 0 < H) :
    max (Real.log (2*B)) (Real.log (2*B/t+N/(H/2))) ≤
        max (Real.log (2*B)) (Real.log (2*B/t+N/H))+Real.log 2 ∧
      max (Real.log (2*B)) (-Real.log (H/2)) ≤
        max (Real.log (2*B)) (-Real.log H)+Real.log 2 := by
  have hLog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hOld : 0 < 2*B/t+N/H := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hNew : 0 < 2*B/t+N/(H/2) := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hDen : 2*B/t+N/(H/2) ≤ 2*(2*B/t+N/H) := by
    have hEq : N/(H/2)=2*(N/H) := by ring
    rw [hEq]
    have hPos : 0 ≤ 2*B/t := by positivity
    linarith only [hPos]
  have hLog := Real.log_le_log hNew hDen
  rw [Real.log_mul (by norm_num) hOld.ne'] at hLog
  constructor
  · apply max_le
    · have h := le_max_left (Real.log (2*B)) (Real.log (2*B/t+N/H))
      linarith only [h,hLog2]
    · have h := le_max_right (Real.log (2*B)) (Real.log (2*B/t+N/H))
      linarith only [h,hLog]
  · rw [Real.log_div hH.ne' (by norm_num)]
    apply max_le
    · have h := le_max_left (Real.log (2*B)) (-Real.log H)
      linarith only [h,hLog2]
    · have h := le_max_right (Real.log (2*B)) (-Real.log H)
      linarith only [h]

theorem dyson_mixed_steep_commonCap_half_height_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r σ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hCut : (P^2)⁻¹ ≤ q+r) (hσ : |σ|=1) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+((σ*q:ℝ):ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-((σ*r:ℝ):ℂ))
    (hwIm : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hzIm : Real.sqrt t/8*Real.exp (-4*r) ≤ z.im) :
    0 < ‖w-z‖ ∧ 0 < ‖w-star z‖ ∧
      |Real.log (‖w-star z‖/‖w-z‖)| ≤
        2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+r) := by
  let B := dysonMixedSourceRadius x ht a b A
  let H := Real.sqrt t/4
  have hB := dysonMixedSourceRadius_bounds x ht (a := a) (b := b) hA
  have hRadius : B ≤ 256*P^3 := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂
    hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP3 : P^3 ≤ P^6 := by
    have h := le_mul_of_one_le_right (pow_nonneg hP0.le 3) (one_le_pow₀ hP : 1 ≤ P^3)
    convert h using 1
    ring
  have hBCap : B ≤ 768*P^6 := by nlinarith only [hRadius,hP3,pow_nonneg hP0.le 6]
  have hH : 0 < H := by dsimp only [H];positivity
  have hHalf : 0 < H/2 := by positivity
  have hε := inverse_square_phase_cutoff_mem hP
  have hShiftOne : |a-b| ≤ 1 := hShift.trans
    ((inv_le_one₀ (by positivity : 0 < 10000*P^10)).mpr (by
      have hP10 : 1 ≤ P^10 := one_le_pow₀ hP
      linarith only [hP10]))
  have hSmall : |a-b| * P*(3+2*B) ≤ (P^2)⁻¹/4 :=
    polynomial_mixed_phase_smallness hP hB.1 hBCap hShift
  obtain ⟨hw,hz⟩ := norm_mixed_steep_pair_le_source_radius x ht hA hX hq hr hσ hW hZ
  have hWLower : H/2*Real.exp (-4*(q+r)) ≤ w.im := by
    have hScale : H/2=Real.sqrt t/8 := by dsimp only [H];ring
    rw [hScale]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hwIm
    linarith only [hr]
  have hZLower : H/2*Real.exp (-4*(q+r)) ≤ z.im := by
    have hScale : H/2=Real.sqrt t/8 := by dsimp only [H];ring
    rw [hScale]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hzIm
    linarith only [hq]
  have hLog := dyson_mixed_steep_pair_log_ratio_bound x ht hP hN hInv hShiftOne
    hB.1 hB.2.1 hB.2.2 hHalf hε.1 hε.2 hCut hSmall hσ hw hz hWLower hZLower hW hZ
  have hPref := dyson_mixed_radius_log_prefactors_le_commonCap x ht hP hN hInv hA hRadius
  have hHalfPref := mixed_radius_log_prefactors_half_height_le
    (zero_lt_one.trans_le hB.1) ht (show 0 ≤ ((m+1:ℕ):ℝ) by positivity) hH
  have hLogCut : -Real.log ((P^2)⁻¹)=2*Real.log P := by rw [Real.log_inv,Real.log_pow];ring
  have hLogTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  refine ⟨hLog.1,hLog.2.1,?_⟩
  have hBound := hLog.2.2
  change |Real.log (‖w-star z‖/‖w-z‖)| ≤
    max (Real.log (2*B)) (Real.log (2*B/t+((m+1:ℕ):ℝ)/(H/2)))+
      max (Real.log (2*B)) (-Real.log (H/2))+Real.log 2-Real.log ((P^2)⁻¹)+11*(q+r) at hBound
  dsimp only [B,H] at hBound hPref hHalfPref
  nlinarith only [hBound,hPref.1,hPref.2,hHalfPref.1,hHalfPref.2,hLogCut,hLogTwo]

end
end AggarwalHuang
