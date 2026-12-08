import AggarwalHuang.RationalArmLogCutReflectionRatio
import AggarwalHuang.DysonSameAscentHalfHeightGeometry
import AggarwalHuang.DysonMixedSteepHalfHeightGeometry
import AggarwalHuang.DysonMixedSteepPolePair
import AggarwalHuang.DysonSmallPhasePointLocalization
import AggarwalHuang.DysonBandSaddleSensitivity
import AggarwalHuang.DysonNearFarLogarithmicBudget

/-! # Source bounds for the undamped logarithmic endpoint kernel on two phase tails -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

theorem dyson_undamped_signed_cut_far_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹)
    (hq : 100*(P^2)⁻¹ ≤ q) (hr : 100*(P^2)⁻¹ ≤ r) {w v z₀ : ℂ}
    (hw : 0 < w.im) (hv : 0 < v.im) (hz₀ : 0 < z₀.im)
    (hW : finiteDysonPhase t a x w=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q:ℂ))
    (hV : finiteDysonPhase t a x v=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(r:ℂ))
    (hZ₀ : finiteDysonPhase t b x z₀=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ))
    (hwIm : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hvIm : Real.sqrt t/8*Real.exp (-4*r) ≤ v.im) (e f : Bool) :
    ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ ≤ 2*dysonNearFarLogConstant P+11*(q+r) ∧
      ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖*
        ‖(deriv (finiteDysonPhase t a x) v)⁻¹‖/‖w-v‖^2 ≤
        64*(1+q⁻¹)*(1+r⁻¹)*(1+(dysonNearFarLogConstant P+11*(q+r))^2) := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε := inverse_square_phase_cutoff_mem hP1
  have hq0 : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hq
  have hr0 : 0 < r := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hr
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le (σ:=1) x ht hv₂ hMass₂ k₂
    (by rw [hGraph₂];exact hBand₂) hP (Or.inl rfl) hε.1.le le_rfl hz₀
    (by rw [hGraph₂];simpa only [Complex.ofReal_one,mul_one] using hZ₀)
  have hIm := Complex.abs_im_le_norm (z₀-stieltjesSpectralPoint u₂ v₂)
  simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hIm
  have hHeight := (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₂ hMass₂ k₂
    (by rw [hGraph₂];exact hBand₂.trans (by norm_num))).le
  have hCoreHeight : Real.sqrt t/8 ≤ z₀.im := by
    linarith only [(abs_le.mp (hIm.trans hSmall)).1,hHeight,hv₂]
  have hCoreHalf : Real.sqrt t/8*Real.exp (-4*(P^2)⁻¹) ≤ z₀.im :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ Real.sqrt t/8)
      (Real.exp_le_one_iff.mpr (by nlinarith only [hε.1]))).trans hCoreHeight
  have hWc : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(((-1:ℝ)*q:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁]
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hW
  have hVc : finiteDysonPhase t a x v=dysonCriticalPhase x ht a+(r:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁];exact hV
  have hZc : finiteDysonPhase t b x z₀=dysonCriticalPhase x ht b-(((-1:ℝ)*(P^2)⁻¹:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂]
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ₀
  have hOpp := dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP1 hN hT hInv hA hAP hX ha hb hShift hq0.le hε.1.le
    (by linarith only [hq0] : (P^2)⁻¹ ≤ q+(P^2)⁻¹)
    (by norm_num : |(-1:ℝ)|=1) hWc hZc hwIm hCoreHalf
  have hZcPlus : finiteDysonPhase t b x z₀=dysonCriticalPhase x ht b+(((P^2)⁻¹:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZc
  have hSame := dyson_same_ascent_core_far_half_height_geometry x ht hv₂ hv₁ hMass₂ hMass₁ hGraph₂ hGraph₁
    hP hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift)
    hε.1.le le_rfl hr hZcPlus hVc hCoreHalf hvIm
  simp only [Complex.star_def] at hOpp hSame
  have hWV : w ≠ z₀ := sub_ne_zero.mp (norm_ne_zero_iff.mp hOpp.1.ne')
  have hWVStar : w ≠ conj z₀ := sub_ne_zero.mp (norm_ne_zero_iff.mp hOpp.2.1.ne')
  have hVV : v ≠ z₀ := (sub_ne_zero.mp (norm_ne_zero_iff.mp hSame.1.ne')).symm
  have hVVStar : v ≠ conj z₀ := by
    intro he
    have heIm := congrArg Complex.im he
    simp only [Complex.conj_im] at heIm
    linarith only [heIm,hv,hz₀]
  have hCut := norm_rationalArmLogCut_conjugateIf_le_log_ratios hWV hWVStar hVV hVVStar e f
  have hSameRatio : |Real.log (‖v-conj z₀‖/‖v-z₀‖)| ≤
      2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*((P^2)⁻¹+r) := by
    have h := hSame.2.2
    rw [norm_sub_rev z₀ v,norm_sub_conj_comm v z₀] at h
    exact h
  constructor
  · have hπ : Real.pi ≤ 4 := Real.pi_lt_four.le
    unfold dysonNearFarLogConstant
    linarith only [hCut,hOpp.2.2,hSameRatio,hε.2,hπ]
  · have hPair := dyson_mixed_steep_pole_pair_le x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁ hq0 hr0 hw hv
      (by rw [hGraph₁];exact hBand₁) (by rw [hGraph₁];exact hBand₁)
      (by rw [hGraph₁];exact hW) (by rw [hGraph₁];exact hV)
      (by rw [hGraph₁,hW,hV]
          have hEq : finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q:ℂ)-
              (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(r:ℂ))= -((q+r:ℝ):ℂ) := by push_cast;ring
          rw [hEq,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos hq0 hr0)]
          linarith only [hq0,hr0])
      (by rw [hGraph₁,hV,hW];
          have hEq : finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(r:ℂ)-
              (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q:ℂ))=((r+q:ℝ):ℂ) := by push_cast;ring
          rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos hr0 hq0)]
          linarith only [hq0,hr0])
    rw [hGraph₁] at hPair
    have hVcMinus : finiteDysonPhase t a x v=dysonCriticalPhase x ht a-(((-1:ℝ)*r:ℝ):ℂ) := by
      simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hVc
    have hGeom := dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₁ hMass₁ hMass₁ hGraph₁ hGraph₁
      hP1 hN hT hInv hA hAP hX ha ha (by simp;positivity) hq0.le hr0.le
      (by linarith only [hq,hε.1,hr0] : (P^2)⁻¹ ≤ q+r)
      (by norm_num : |(-1:ℝ)|=1) hWc hVcMinus hwIm hvIm
    have hLBound : |Real.log (‖w-conj v‖/‖w-v‖)| ≤ dysonNearFarLogConstant P+11*(q+r) := by
      simp only [Complex.star_def] at hGeom
      unfold dysonNearFarLogConstant
      linarith only [hGeom.2.2]
    have hUpper0 : 0 ≤ dysonNearFarLogConstant P+11*(q+r) :=
      (abs_nonneg (Real.log (‖w-conj v‖/‖w-v‖))).trans hLBound
    have hSq := (sq_le_sq₀ (abs_nonneg (Real.log (‖w-conj v‖/‖w-v‖))) hUpper0).mpr hLBound
    rw [sq_abs] at hSq
    exact hPair.trans (mul_le_mul_of_nonneg_left (add_le_add_left hSq 1) (by positivity))

end
end AggarwalHuang
