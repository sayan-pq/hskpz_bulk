import AggarwalHuang.DysonAscentEndpointLogGeometry
import AggarwalHuang.ReflectedEndpointComplexLogBound

/-! # A descent stays logarithmically separated from either neighboring ascent cutoff -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_descent_neighbor_endpoint_log_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t a x z₀=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ))
    (V : C(Ioi (0:ℝ),ℂ)) (hVU : ∀ q,0 < (V q).im)
    (hVP : ∀ q,finiteDysonPhase t b x (V q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hVE : Tendsto V (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let c := (finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b).re
    ((P^2)⁻¹/2 ≤ c ∧ c ≤ 2*(P^2)⁻¹ ∧ 0 < c ∧ c ≤ 1) ∧
      ∀ q : Ioi (0:ℝ),
        |Real.log ‖V q-z₀‖| ≤ dysonNearFarLogConstant P+11*q.val+|Real.log (q.val+c)| ∧
        |Real.log ‖V q-conj z₀‖| ≤ dysonNearFarLogConstant P+11*q.val := by
  intro c
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε := inverse_square_phase_cutoff_mem hP1
  have hBandOwn₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4 := by rw [hGraph₁];exact hBand₁
  have hOffset := dyson_small_ascent_mixed_phase_offset_bounds x ht hv₁ hMass₁ k₁ hBandOwn₁ hP hN hT hInv hb
    (by rw [hGraph₁];exact ha) (by simpa only [hGraph₁,abs_sub_comm] using hShift) hz₀
    (by rw [hGraph₁];exact hZ₀)
  have hHeight₀ := dyson_small_ascent_point_half_height x ht hv₁ hMass₁ k₁ hBandOwn₁ hP hε.1.le le_rfl hz₀
    (by rw [hGraph₁];exact hZ₀)
  have hHeightV (q : Ioi (0:ℝ)) : Real.sqrt t/8*Real.exp (-4*q.val) ≤ (V q).im := by
    have hBandOwn₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
        Real.pi*((k₂:ℝ)+1/2)| ≤ 1/2 := by rw [hGraph₂];exact hBand₂.trans (by norm_num)
    have hPhase (r : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (V r)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ)*((-1:ℝ):ℂ) := by
      rw [hGraph₂]
      simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,sub_eq_add_neg] using hVP r
    have h := dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂ hBandOwn₂
      (Or.inr rfl) V hVU hPhase hVE q
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] : Real.sqrt t/8 ≤ Real.sqrt t/4)
      (Real.exp_nonneg _)).trans h
  refine ⟨hOffset.2,?_⟩
  intro q
  have hq : 0 < q.val := q.property
  have hOff : (-1:ℝ)*q.val ≠ c := by
    have hc : 0 < c := hOffset.2.2.2.1
    intro he
    nlinarith only [hc,hq,he]
  let B := dysonMixedSourceRadius x ht a b A
  let H := Real.sqrt t/4
  let H' := H/2*Real.exp (-4)
  have hB := dysonMixedSourceRadius_bounds x ht (a:=a) (b:=b) hA
  have hB1 : 1 ≤ B := hB.1
  have hH : 0 < H := by dsimp only [H];positivity
  have hH' : 0 < H' := by dsimp only [H'];positivity
  have hRadius := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP1 hN hT hInv hA hAP hX ha hb
  have hCritical₁ := dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁
  have hCritical₂ := dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂
  have hZPhase : finiteDysonPhase t a x z₀=dysonCriticalPhase x ht a+(((P^2)⁻¹:ℝ):ℂ) := by rw [hCritical₁];exact hZ₀
  have hVPhase : finiteDysonPhase t b x (V q)=dysonCriticalPhase x ht b-(q.val:ℂ) := by rw [hCritical₂];exact hVP q
  have hNorm₀ := norm_steep_point_le_source_radius (σ:=1) x ht hA hX hε.1.le (by norm_num)
    (by simpa only [one_mul] using hZPhase)
  have hNormV := norm_steep_point_le_source_radius (σ:= -1) x ht hA hX q.property.le (by norm_num)
    (by simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hVPhase)
  have hBa : dysonPhasePairRadiusBase (m+1) t a A (dysonCriticalPhase x ht a) ≤ B := le_max_left _ _
  have hBb : dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b) ≤ B := le_max_right _ _
  have hNorm₀' : ‖z₀‖ ≤ 2*B+q.val := by linarith only [hNorm₀,hBa,hB1,hε.2,hq]
  have hNormV' : ‖V q‖ ≤ 2*B+q.val := by linarith only [hNormV,hBb,hB1]
  have hHBound : H' ≤ Real.sqrt t/8 := by
    have hExp : Real.exp (-4:ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [H',H]
    have h := mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ Real.sqrt t/8)
    nlinarith only [h]
  have hVH : H'*Real.exp (-4*q.val) ≤ (V q).im :=
    (mul_le_mul_of_nonneg_right hHBound (Real.exp_nonneg _)).trans (hHeightV q)
  have hZH : H'*Real.exp (-4*q.val) ≤ z₀.im := by
    have hExp : Real.exp (-4*q.val) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hq])
    exact ((mul_le_mul_of_nonneg_left hExp hH'.le).trans_eq (mul_one _)).trans (hHBound.trans hHeight₀)
  have hE : |b| ≤ 2*B := by linarith only [hB.2.2,hB1]
  have hSame := dyson_fixed_phase_point_log_distance_budget (σ:= -1) x ht
    (by linarith only [hB1] : 1 ≤ 2*B) hH' (by norm_num : (0:ℝ) ≤ 4) hE q.property.le
    hNormV' hNorm₀' hVH hZH (by simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hVPhase)
    hOff
  have hCross := dyson_cross_pair_log_distance_budget (by linarith only [hB1] : 1 ≤ 2*B)
    hH' (by norm_num : (0:ℝ) ≤ 4) q.property.le hNormV' hNorm₀' hVH hz₀.le
  have hPref := dyson_mixed_radius_log_prefactors_le_commonCap x ht hP1 hN hInv hA hRadius
  have hHalf := mixed_radius_log_prefactors_half_height_le (zero_lt_one.trans_le hB1) ht
    (show 0 ≤ ((m+1:ℕ):ℝ) by positivity) hH
  have hScale := log_prefactors_double_radius_exponential_height_le (zero_lt_one.trans_le hB1) ht
    (show 0 ≤ ((m+1:ℕ):ℝ) by positivity) (half_pos hH)
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLog768 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
  have hLog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLog2Up : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    exact h
  dsimp only [B,H,H'] at hSame hCross hPref hHalf hScale
  have hAbs : |(-1:ℝ)*q.val-c|=q.val+c := by
    rw [show (-1:ℝ)*q.val-c= -(q.val+c) by ring,abs_neg,
      abs_of_pos (by have hc : 0 < c := hOffset.2.2.2.1;linarith only [hc,hq])]
  change |Real.log ‖V q-z₀‖| ≤ _+_+|Real.log (|(-1:ℝ)*q.val-c|)| at hSame
  rw [hAbs] at hSame
  constructor
  · dsimp only [dysonNearFarLogConstant]
    nlinarith only [hSame,hPref.1,hHalf.1,hScale.1,hLogP,hLog768,hLog2,hLog2Up,hq]
  · change |Real.log ‖V q-star z₀‖| ≤ _
    dsimp only [dysonNearFarLogConstant]
    nlinarith only [hCross.2,hPref.2,hHalf.2,hScale.2,hLogP,hLog768,hLog2,hLog2Up,hq]


theorem abs_log_add_inverse_square_cutoff_le {P q c : ℝ}
    (hP : 2 ≤ P) (hq : 0 ≤ q) (hc : (P^2)⁻¹/2 ≤ c) (hc1 : c ≤ 1) :
    |Real.log (q+c)| ≤ 2*Real.log P+q+1 := by
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hqc : 0 < q+c := by linarith only [hε,hq,hc]
  have hLo := Real.log_le_log (half_pos hε) (show (P^2)⁻¹/2 ≤ q+c by linarith only [hq,hc])
  rw [Real.log_div (ne_of_gt hε) (by norm_num : (2:ℝ)≠0),Real.log_inv,Real.log_pow] at hLo
  norm_num only [Nat.cast_ofNat] at hLo
  have hHi := Real.log_le_sub_one_of_pos hqc
  have hL : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hL2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact abs_le.mpr ⟨by linarith only [hLo,hL2,hq],by linarith only [hHi,hc1,hL]⟩

theorem dyson_descent_neighbor_endpoint_complex_log_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t a x z₀=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ))
    (V : C(Ioi (0:ℝ),ℂ)) (hVU : ∀ q,0 < (V q).im)
    (hVP : ∀ q,finiteDysonPhase t b x (V q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hVE : Tendsto V (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    ∀ q : Ioi (0:ℝ),∀ e f : Bool,
      ‖Complex.log (dysonConjugateIf e (V q)-dysonConjugateIf f z₀)‖ ≤
        30000*Real.log P+30*q.val := by
  have hGeo := dyson_descent_neighbor_endpoint_log_geometry x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    hz₀ hZ₀ V hVU hVP hVE
  intro q e f
  have hq : 0 < q.val := q.property
  let c := (finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b).re
  have hPlus := abs_log_add_inverse_square_cutoff_le (P:=P) (q:=q.val) (c:=c)
    (by linarith only [hP]) q.property.le hGeo.1.1 hGeo.1.2.2.2
  have hC := dysonNearFarLogConstant_bounds (show 2 ≤ P by linarith only [hP])
  have hSame := (hGeo.2 q).1
  have hCross := (hGeo.2 q).2
  have hAbs := abs_log_norm_signed_sub_le hSame hCross
    (le_add_of_nonneg_right (abs_nonneg (Real.log (q.val+c)))) e f
  have hNorm := norm_complex_log_le_abs_real_log_norm_add_pi
    (dysonConjugateIf e (V q)-dysonConjugateIf f z₀)
  have hL : 1 ≤ Real.log P := (Real.le_log_iff_exp_le (by linarith only [hP] : 0 < P)).mpr
    (by linarith only [hP,Real.exp_one_lt_d9])
  dsimp only [c] at hPlus
  nlinarith only [hPlus,hC.2,hAbs,hNorm,hL,Real.pi_lt_four,hq]

end
end AggarwalHuang
