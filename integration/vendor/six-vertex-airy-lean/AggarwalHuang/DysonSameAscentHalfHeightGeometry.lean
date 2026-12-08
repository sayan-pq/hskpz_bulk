import AggarwalHuang.DysonMixedSteepHalfHeightGeometry
import AggarwalHuang.DysonCoreFarAscentPhaseGap

/-! # Logarithmic geometry of a small ascent core and an ascent tail -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem log_prefactors_double_radius_exponential_height_le {B t N H : ℝ}
    (hB : 0 < B) (ht : 0 < t) (hN : 0 ≤ N) (hH : 0 < H) :
    max (Real.log (2*(2*B))) (Real.log (2*(2*B)/t+N/(H*Real.exp (-4)))) ≤
        max (Real.log (2*B)) (Real.log (2*B/t+N/H))+Real.log 2+4 ∧
      max (Real.log (2*(2*B))) (-Real.log (H*Real.exp (-4))) ≤
        max (Real.log (2*B)) (-Real.log H)+Real.log 2+4 := by
  have hLog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hExp : 1 ≤ Real.exp (4:ℝ) := Real.one_le_exp (by norm_num)
  have hOld : 0 < 2*B/t+N/H := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hNew : 0 < 2*(2*B)/t+N/(H*Real.exp (-4)) :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hRatio : N/(H*Real.exp (-4))=(N/H)*Real.exp (4:ℝ) := by
    rw [Real.exp_neg,div_eq_mul_inv,mul_inv,inv_inv]
    ring
  have hDen : 2*(2*B)/t+N/(H*Real.exp (-4)) ≤
      (2*Real.exp (4:ℝ))*(2*B/t+N/H) := by
    rw [hRatio]
    have hFirst := mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ 4*B/t)
    have hSecond : 0 ≤ (N/H)*Real.exp (4:ℝ) := by positivity
    ring_nf at hFirst hSecond ⊢
    nlinarith only [hFirst,hSecond]
  have hLog := Real.log_le_log hNew hDen
  rw [Real.log_mul (by positivity : 2*Real.exp (4:ℝ) ≠ 0) hOld.ne',
    Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at hLog
  have hRad : Real.log (2*(2*B))=Real.log (2*B)+Real.log 2 := by
    rw [show 2*(2*B)=(2*B)*2 by ring,Real.log_mul (by positivity) (by norm_num)]
  constructor
  · apply max_le
    · rw [hRad]
      have h := le_max_left (Real.log (2*B)) (Real.log (2*B/t+N/H))
      linarith only [h]
    · have h := le_max_right (Real.log (2*B)) (Real.log (2*B/t+N/H))
      linarith only [h,hLog]
  · rw [Real.log_mul hH.ne' (Real.exp_ne_zero _),Real.log_exp]
    apply max_le
    · rw [hRad]
      have h := le_max_left (Real.log (2*B)) (-Real.log H)
      linarith only [h]
    · have h := le_max_right (Real.log (2*B)) (-Real.log H)
      linarith only [h,hLog2]

theorem dyson_ascent_pair_half_height_geometry_of_gap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hq : 0 ≤ q) (hCore : q ≤ (P^2)⁻¹)
    (hFar : (P^2)⁻¹ ≤ r) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(q:ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(r:ℂ))
    (hwIm : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hzIm : Real.sqrt t/8*Real.exp (-4*r) ≤ z.im)
    (hGap : r/2 ≤ ‖finiteDysonPhase t a x z-finiteDysonPhase t a x w‖) :
    (0 < ‖w-z‖ ∧ 0 < ‖w-star z‖ ∧
      |Real.log (‖w-star z‖/‖w-z‖)| ≤
        2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+r)) ∧
      (|Real.log ‖w-z‖| ≤ 2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+r) ∧
       |Real.log ‖w-star z‖| ≤ 2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+r)) := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε := inverse_square_phase_cutoff_mem hP1
  have hr : 0 < r := hε.1.trans_le hFar
  have hq1 : q ≤ 1 := by linarith only [hCore,hε.2]
  let B := dysonMixedSourceRadius x ht a b A
  let H := Real.sqrt t/4
  let H' := (H/2)*Real.exp (-4)
  have hB := dysonMixedSourceRadius_bounds x ht (a:=a) (b:=b) hA
  have hH : 0 < H := by dsimp only [H];positivity
  have hH' : 0 < H' := by dsimp only [H'];positivity
  have hRadius := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂
    hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hT hInv hA hAP hX ha hb
  have hw₀ := norm_steep_point_le_source_radius (σ:=1) x ht hA hX hq (by norm_num)
    (by simpa only [one_mul] using hW)
  have hz₀ := norm_steep_point_le_source_radius (σ:=1) x ht hA hX hr.le (by norm_num)
    (by simpa only [one_mul] using hZ)
  have hBa : dysonPhasePairRadiusBase (m+1) t a A (dysonCriticalPhase x ht a) ≤ B := le_max_left _ _
  have hBb : dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b) ≤ B := le_max_right _ _
  have hB1 : 1 ≤ B := hB.1
  have hw : ‖w‖ ≤ 2*B+(0+r) := by linarith only [hw₀,hBa,hq1,hB1,hr]
  have hz : ‖z‖ ≤ 2*B+(0+r) := by linarith only [hz₀,hBb,hB1]
  have hWH : H'*Real.exp (-4*(0+r)) ≤ w.im := by
    have hEq : H'*Real.exp (-4*(0+r))=Real.sqrt t/8*Real.exp (-4-4*r) := by
      dsimp only [H',H]
      rw [mul_assoc,←Real.exp_add]
      congr 1
      · ring
      · congr 1; ring
    rw [hEq]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hwIm
    linarith only [hq1,hr]
  have hZH : H'*Real.exp (-4*(0+r)) ≤ z.im := by
    have hEq : H'*Real.exp (-4*(0+r))=Real.sqrt t/8*Real.exp (-4-4*r) := by
      dsimp only [H',H]
      rw [mul_assoc,←Real.exp_add]
      congr 1
      · ring
      · congr 1; ring
    rw [hEq]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hzIm
    linarith only [hr]
  rw [norm_sub_rev] at hGap
  have hE : |a| ≤ 2*B := by linarith only [hB.2.1,hB1]
  have hSame := dyson_pair_log_distance_cutoff_budget_of_phase_gap (q:=0) (r:=r) x ht
    (by linarith only [hB1] : 1 ≤ 2*B) hH' (by norm_num : (0:ℝ) ≤ 4) hE hw hz hWH hZH
    hε.1 hε.2 (by simpa only [zero_add] using hFar) (by simpa only [zero_add] using hGap)
  have hCross := dyson_cross_pair_log_distance_budget (by linarith only [hB1] : 1 ≤ 2*B)
    hH' (by norm_num : (0:ℝ) ≤ 4) (by linarith only [hr] : 0 ≤ 0+r)
    hw hz hWH (by
      have hPos : 0 < H'*Real.exp (-4*(0+r)) := by positivity
      linarith only [hPos,hZH])
  have hSamePos := (dyson_pair_log_distance_bound_of_phase_gap (q:=0) (r:=r) x ht
    (by linarith only [hB1,hr] : 0 < 2*B+(0+r))
    (by positivity : 0 < H'*Real.exp (-4*(0+r)))
    (hE.trans (by linarith only [hr])) hw hz hWH hZH (by linarith only [hr])
    (by simpa only [zero_add] using hGap)).1
  have hPref := dyson_mixed_radius_log_prefactors_le_commonCap x ht hP1 hN hInv hA hRadius
  have hHalf := mixed_radius_log_prefactors_half_height_le (zero_lt_one.trans_le hB1) ht
    (show 0 ≤ ((m+1:ℕ):ℝ) by positivity) hH
  have hScale := log_prefactors_double_radius_exponential_height_le (zero_lt_one.trans_le hB1) ht
    (show 0 ≤ ((m+1:ℕ):ℝ) by positivity) (half_pos hH)
  have hCutLog : -Real.log ((P^2)⁻¹)=2*Real.log P := by rw [Real.log_inv,Real.log_pow];ring
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have hTri := abs_sub (Real.log ‖w-star z‖) (Real.log ‖w-z‖)
  have hLogDiv := Real.log_div hCross.1.ne' hSamePos.ne'
  dsimp only [H',H,B] at hSame hCross hPref hHalf hScale
  simp only [zero_add] at hSame hCross
  have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLog7680 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
  have hLog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨⟨hSamePos,hCross.1,?_⟩,?_,?_⟩
  · rw [hLogDiv]
    nlinarith only [hTri,hSame,hCross.2,hPref.1,hPref.2,hHalf.1,hHalf.2,hScale.1,hScale.2,hCutLog,hLog2,hq]
  · nlinarith only [hSame,hPref.1,hHalf.1,hScale.1,hCutLog,hLog2,hLogP0,hLog7680,hq,hr]
  · nlinarith only [hCross.2,hPref.2,hHalf.2,hScale.2,hLog2,hLogP0,hLog7680,hLog20,hq,hr]

theorem dyson_same_ascent_small_core_far_half_height_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq : 0 ≤ q) (hCore : q ≤ (P^2)⁻¹/1000)
    (hFar : (P^2)⁻¹ ≤ r) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(q:ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(r:ℂ))
    (hwIm : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hzIm : Real.sqrt t/8*Real.exp (-4*r) ≤ z.im) :
    0 < ‖w-z‖ ∧ 0 < ‖w-star z‖ ∧
      |Real.log (‖w-star z‖/‖w-z‖)| ≤
        2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+r) := by
  have hGap := (dyson_mixed_ascent_phase_gap_of_small_core_and_tail x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift hq hCore hFar hW hZ).1
  exact (dyson_ascent_pair_half_height_geometry_of_gap x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP hN hT hInv hA hAP hX ha hb hq (by linarith only [hCore,hq]) hFar hW hZ hwIm hzIm hGap).1

theorem dyson_same_ascent_core_far_half_height_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq : 0 ≤ q) (hCore : q ≤ (P^2)⁻¹)
    (hFar : 100*(P^2)⁻¹ ≤ r) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(q:ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(r:ℂ))
    (hwIm : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hzIm : Real.sqrt t/8*Real.exp (-4*r) ≤ z.im) :
    0 < ‖w-z‖ ∧ 0 < ‖w-star z‖ ∧
      |Real.log (‖w-star z‖/‖w-z‖)| ≤
        2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+r) := by
  have hGap := (dyson_mixed_ascent_phase_gap_of_core_and_far_tail x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift hq hCore hFar hW hZ).1
  have hε := inverse_square_phase_cutoff_mem (show 1 ≤ P by linarith only [hP])
  exact (dyson_ascent_pair_half_height_geometry_of_gap x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP hN hT hInv hA hAP hX ha hb hq hCore (by linarith only [hFar,hε.1]) hW hZ hwIm hzIm hGap).1

theorem dyson_same_ascent_core_far_half_height_log_distances {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq : 0 ≤ q) (hCore : q ≤ (P^2)⁻¹)
    (hFar : 100*(P^2)⁻¹ ≤ r) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(q:ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(r:ℂ))
    (hwIm : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hzIm : Real.sqrt t/8*Real.exp (-4*r) ≤ z.im) :
    |Real.log ‖w-z‖| ≤
        2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+r) ∧
      |Real.log ‖w-star z‖| ≤
        2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+r) := by
  have hGap := (dyson_mixed_ascent_phase_gap_of_core_and_far_tail x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift hq hCore hFar hW hZ).1
  have hε := inverse_square_phase_cutoff_mem (show 1 ≤ P by linarith only [hP])
  exact (dyson_ascent_pair_half_height_geometry_of_gap x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP hN hT hInv hA hAP hX ha hb hq hCore (by linarith only [hFar,hε.1]) hW hZ hwIm hzIm hGap).2

end
end AggarwalHuang
