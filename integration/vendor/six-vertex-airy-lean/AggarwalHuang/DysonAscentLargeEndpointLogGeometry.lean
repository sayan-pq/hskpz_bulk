import AggarwalHuang.DysonAscentEndpointLogGeometry
import AggarwalHuang.DysonBandPhaseCriticalEndpoint

/-! # Shifted logarithmic geometry for arbitrary large ascent endpoints -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem dyson_ascent_point_height_lower_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (hq : 0 < q) {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)) :
    Real.sqrt t/4*Real.exp (-4*q) ≤ z.im := by
  obtain ⟨W,hBase,hUpper,hWP,-⟩ := exists_dyson_band_global_steep_branch x ht hv hMass k hBand
    (σ:=1) (Or.inl rfl) hq hz (by simpa only [Complex.ofReal_one,mul_one] using hPhase)
  have h := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv hMass k hBand
    (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) W hUpper hWP ⟨q,hq⟩
  rw [hBase] at h
  exact h

theorem log_prefactors_add_radius_exponential_height_le {B t N H q : ℝ}
    (hB : 1 ≤ B) (ht : 0 < t) (hN : 0 ≤ N) (hH : 0 < H) (hq : 0 ≤ q) :
    max (Real.log (2*(B+q))) (Real.log (2*(B+q)/t+N/(H*Real.exp (-4*q)))) ≤
        max (Real.log (2*B)) (Real.log (2*B/t+N/H))+5*q ∧
      max (Real.log (2*(B+q))) (-Real.log (H*Real.exp (-4*q))) ≤
        max (Real.log (2*B)) (-Real.log H)+5*q := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hRadius : B+q ≤ B*(1+q) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hB) hq]
  have hExp : 1 ≤ Real.exp (4*q) := Real.one_le_exp (by positivity)
  have hOld : 0 < 2*B/t+N/H := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hNew : 0 < 2*(B+q)/t+N/(H*Real.exp (-4*q)) :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hRatio : N/(H*Real.exp (-4*q))=(N/H)*Real.exp (4*q) := by
    rw [neg_mul,Real.exp_neg,div_eq_mul_inv,mul_inv,inv_inv]
    ring
  have hDen : 2*(B+q)/t+N/(H*Real.exp (-4*q)) ≤
      (2*B/t+N/H)*(1+q)*Real.exp (4*q) := by
    have hFirst : 2*(B+q)/t ≤ (2*B/t)*(1+q) := by
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRadius (by norm_num : (0:ℝ) ≤ 2)) ht.le
      convert h using 1;ring
    have hFirstExp := mul_le_mul_of_nonneg_left hExp (show 0 ≤ (2*B/t)*(1+q) by positivity)
    have hSecond := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 1+q by linarith only [hq])
      (show 0 ≤ (N/H)*Real.exp (4*q) by positivity)
    rw [hRatio]
    nlinarith only [hFirst,hFirstExp,hSecond]
  have hLogL := Real.log_le_log hNew hDen
  rw [Real.log_mul (mul_ne_zero hOld.ne' (by positivity : 1+q ≠ 0)) (Real.exp_ne_zero _),
    Real.log_mul hOld.ne' (by positivity : 1+q ≠ 0),Real.log_exp] at hLogL
  have hLogOne : Real.log (1+q) ≤ q := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+q)
    linarith only [h]
  have hLogR : Real.log (2*(B+q)) ≤ Real.log (2*B)+q := by
    have h := Real.log_le_log (by positivity : 0 < 2*(B+q))
      (mul_le_mul_of_nonneg_left hRadius (by norm_num : (0:ℝ) ≤ 2))
    rw [show 2*(B*(1+q))=(2*B)*(1+q) by ring,
      Real.log_mul (by positivity : 2*B ≠ 0) (by positivity : 1+q ≠ 0)] at h
    linarith only [h,hLogOne]
  constructor
  · apply max_le
    · have h := le_max_left (Real.log (2*B)) (Real.log (2*B/t+N/H))
      linarith only [hLogR,h,hq]
    · have h := le_max_right (Real.log (2*B)) (Real.log (2*B/t+N/H))
      linarith only [hLogL,hLogOne,h]
  · rw [Real.log_mul hH.ne' (Real.exp_ne_zero _),Real.log_exp]
    apply max_le
    · have h := le_max_left (Real.log (2*B)) (-Real.log H)
      linarith only [hLogR,h,hq]
    · have h := le_max_right (Real.log (2*B)) (-Real.log H)
      linarith only [h,hq]

theorem dyson_ascent_large_neighbor_endpoint_log_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q₀ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq₀ : 1 ≤ q₀) {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t a x z₀=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q₀:ℂ))
    (V : C(Ioi (0:ℝ),ℂ)) (hVU : ∀ q,0 < (V q).im)
    (hVP : ∀ q,finiteDysonPhase t b x (V q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
 :
    let c := (finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b).re
    (q₀/2 ≤ c ∧ c ≤ 2*q₀ ∧ 0 < c) ∧
      ∀ q : Ioi (0:ℝ),q.val ≠ c →
        |Real.log ‖V q-z₀‖| ≤ dysonNearFarLogConstant P+100*q₀+11*q.val+|Real.log (|q.val-c|)| ∧
        |Real.log ‖V q-conj z₀‖| ≤ dysonNearFarLogConstant P+100*q₀+11*q.val := by
  intro c
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hq₀0 : 0 < q₀ := zero_lt_one.trans_le hq₀
  let B := dysonMixedSourceRadius x ht a b A
  let H := Real.sqrt t/4
  have hB := dysonMixedSourceRadius_bounds x ht (a:=a) (b:=b) hA
  have hB1 : 1 ≤ B := hB.1
  have hH : 0 < H := by dsimp only [H];positivity
  have hRadius := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP1 hN hT hInv hA hAP hX ha hb
  have hCritical₁ := dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁
  have hCritical₂ := dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂
  have hZPhase : finiteDysonPhase t a x z₀=dysonCriticalPhase x ht a+(q₀:ℂ) := by
    rw [hCritical₁];exact hZ₀
  have hNorm₀ := norm_steep_point_le_source_radius (σ:=1) x ht hA hX hq₀0.le (by norm_num)
    (by simpa only [one_mul] using hZPhase)
  have hBa : dysonPhasePairRadiusBase (m+1) t a A (dysonCriticalPhase x ht a) ≤ B := le_max_left _ _
  have hBb : dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b) ≤ B := le_max_right _ _
  have hNorm₀B : ‖z₀‖ ≤ B+q₀ := by linarith only [hNorm₀,hBa]
  have hBCap : B ≤ 768*P^6 := by
    have hPow : P^3 ≤ P^6 := pow_le_pow_right₀ hP1 (by norm_num : (3:ℕ) ≤ 6)
    nlinarith only [hRadius,hPow,pow_nonneg hP0.le 6]
  have hε := inverse_square_phase_cutoff_mem hP1
  have hSmall := polynomial_mixed_phase_smallness hP1 hB1 hBCap hShift
  have hCoeff : |a-b| * P ≤ 1/4 := by
    have hMul := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 3+2*B by linarith only [hB1])
      (mul_nonneg (abs_nonneg (a-b)) hP0.le)
    nlinarith only [hMul,hSmall,hε.2]
  have hShiftOne : |a-b| ≤ 1 := by
    have h := le_mul_of_one_le_right (abs_nonneg (a-b)) hP1
    linarith only [h,hCoeff]
  have hError := dyson_mixed_observation_phase_error_le x ht hP1 hN hInv hShiftOne hB.2.1 hB.2.2 hNorm₀B
  have hPhaseEq : finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b-(q₀:ℂ)=
      (finiteDysonPhase t b x z₀-finiteDysonPhase t a x z₀)+
        (dysonCriticalPhase x ht a-dysonCriticalPhase x ht b) := by rw [hZPhase];ring
  have hTri := norm_add_le (finiteDysonPhase t b x z₀-finiteDysonPhase t a x z₀)
    (dysonCriticalPhase x ht a-dysonCriticalPhase x ht b)
  rw [norm_sub_rev (finiteDysonPhase t b x z₀) (finiteDysonPhase t a x z₀)] at hTri
  have hAbs := Complex.abs_re_le_norm (finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b-(q₀:ℂ))
  rw [hPhaseEq] at hAbs
  have hErrorHalf : |a-b| * P*(3+2*B+q₀) ≤ q₀/2 := by
    have hqScaled := mul_le_mul_of_nonneg_right hCoeff hq₀0.le
    nlinarith only [hSmall,hqScaled,hε.2,hq₀]
  have hOffset : |c-q₀| ≤ q₀/2 := by
    change |(finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b).re-q₀| ≤ _
    have hBound := hError.trans hErrorHalf
    have h := hAbs.trans (hTri.trans (by simpa only [add_comm] using hBound))
    rw [←hPhaseEq] at h
    simpa only [Complex.sub_re,Complex.ofReal_re] using h
  have hBandOwn₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2 := by rw [hGraph₁];exact hBand₁.trans_lt (by norm_num)
  have hHeight₀ : H*Real.exp (-4*q₀) ≤ z₀.im := dyson_ascent_point_height_lower_bound x ht hv₁ hMass₁ k₁
    hBandOwn₁ hq₀0 hz₀ (by rw [hGraph₁];exact hZ₀)
  have hBandOwn₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2 := by rw [hGraph₂];exact hBand₂.trans_lt (by norm_num)
  have hVP' (r : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (V r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ)*((1:ℝ):ℂ) := by
    rw [hGraph₂];simpa only [Complex.ofReal_one,mul_one] using hVP r
  have hHeightV (r : Ioi (0:ℝ)) : H*Real.exp (-4*r.val) ≤ (V r).im :=
    dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₂ hMass₂ k₂ hBandOwn₂
      (Or.inl rfl) V hVU hVP' r
  refine ⟨⟨by linarith only [(abs_le.mp hOffset).1],by linarith only [(abs_le.mp hOffset).2,hq₀0],
    by linarith only [(abs_le.mp hOffset).1,hq₀0]⟩,?_⟩
  intro r hOff
  have hr : 0 < r.val := r.property
  let B' := B+q₀
  let H' := H*Real.exp (-4*q₀)
  have hB' : 1 ≤ B' := by dsimp only [B'];linarith only [hB1,hq₀0]
  have hH' : 0 < H' := by dsimp only [H'];positivity
  have hVPhase : finiteDysonPhase t b x (V r)=dysonCriticalPhase x ht b+(r.val:ℂ) := by
    rw [hCritical₂];exact hVP r
  have hNormV := norm_steep_point_le_source_radius (σ:=1) x ht hA hX r.property.le (by norm_num)
    (by simpa only [one_mul] using hVPhase)
  have hNormV' : ‖V r‖ ≤ B'+r.val := by dsimp only [B'];linarith only [hNormV,hBb,hq₀0]
  have hNorm₀' : ‖z₀‖ ≤ B'+r.val := by dsimp only [B'];linarith only [hNorm₀B,hr]
  have hExp₀ : Real.exp (-4*q₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hq₀0])
  have hExpR : Real.exp (-4*r.val) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hr])
  have hVH : H'*Real.exp (-4*r.val) ≤ (V r).im := by
    have h := mul_le_mul_of_nonneg_left hExp₀ (mul_nonneg hH.le (Real.exp_nonneg (-4*r.val)))
    have h' : H'*Real.exp (-4*r.val) ≤ H*Real.exp (-4*r.val) := by
      dsimp only [H']
      nlinarith only [h]
    exact h'.trans (hHeightV r)
  have hZH : H'*Real.exp (-4*r.val) ≤ z₀.im :=
    ((mul_le_mul_of_nonneg_left hExpR hH'.le).trans_eq (mul_one _)).trans hHeight₀
  have hObs : |b| ≤ B' := by dsimp only [B'];linarith only [hB.2.2,hq₀0]
  have hSame := dyson_fixed_phase_point_log_distance_budget (σ:=1) x ht hB' hH'
    (by norm_num : (0:ℝ) ≤ 4) hObs r.property.le hNormV' hNorm₀' hVH hZH
    (by simpa only [one_mul] using hVPhase) (by simpa only [one_mul] using hOff)
  have hCross := dyson_cross_pair_log_distance_budget hB' hH' (by norm_num : (0:ℝ) ≤ 4)
    r.property.le hNormV' hNorm₀' hVH hz₀.le
  have hPref := dyson_mixed_radius_log_prefactors_le_commonCap x ht hP1 hN hInv hA hRadius
  have hScale := log_prefactors_add_radius_exponential_height_le hB1 ht
    (show 0 ≤ ((m+1:ℕ):ℝ) by positivity) hH hq₀0.le
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLog768 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
  have hLog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  dsimp only [B',H'] at hSame hCross
  dsimp only [B,H] at hSame hCross hPref hScale
  simp only [one_mul] at hSame
  change |Real.log ‖V r-z₀‖| ≤ _+_+|Real.log (|r.val-c|)| at hSame
  constructor
  · unfold dysonNearFarLogConstant
    nlinarith only [hSame,hPref.1,hScale.1,hLogP,hLog768,hLog2,hq₀0,hr]
  · change |Real.log ‖V r-star z₀‖| ≤ _
    unfold dysonNearFarLogConstant
    nlinarith only [hCross.2,hPref.2,hScale.2,hLogP,hLog768,hLog2,hq₀0,hr]

end
end AggarwalHuang
