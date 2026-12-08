import AggarwalHuang.DysonOriginalGraphResiduePhaseCore
import AggarwalHuang.DysonSmallPhasePolynomialPosition

/-! # A genuinely exterior polynomial vertical line suffices for the original GR core -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

theorem dyson_halfPhase_window_original_graph_residue_phase_core_integrable_commonCap_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b P cL : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹) (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t b x (GB.path y)).im=(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t b x (GB.path y)).re ≤ (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re)
    (hEven : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU : ∀ q,0 < (W q).im) (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hWP : ∀ q,finiteDysonPhase t a x (W q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZ₁P : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂P : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (haCap : |a| ≤ P) (hbCap : |b| ≤ P) (hLine : cL < -(3*P))
    (eW f₁ f₂ : Bool) :
    let K := dysonSignedOriginalGraphResiduePhaseKernel x GB t a b cL W Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) eW f₁ f₂
    let Q := 100*(P^2)⁻¹
    IntegrableOn K (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume ∧
      (∫ p in Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖K p‖ ∂threeParameterVolume) ≤ 10000000000000*Real.log P := by
  intro K Q
  have hBands :
      |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 := by
    rcases le_total a b with hab|hba
    · obtain ⟨hA,hB,-⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
        hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ (by linarith only [hP]) hN hInv hab ha hb
      exact ⟨hA,hB⟩
    · obtain ⟨hB,hA,-⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
        hv₂ hv₁ hMass₂ hMass₁ hGraph₂ hGraph₁ (by linarith only [hP]) hN hInv hba hb ha
      exact ⟨hA,hB⟩
  have hLeft₁ (q : ℝ) (hq : q ∈ Ioo 0 Q) :
      cL < (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) q).re := by
    let z := Z₁ ⟨q,hq.1⟩
    have hNorm := (dyson_band_small_phase_point_commonCap_bounds x ht hv₂ hMass₂ hGraph₂ k
      (hBands.2.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) hP hN hT hInv hbCap
      (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hq.1.le hq.2.le (hZ₁U ⟨q,hq.1⟩)
      (by simpa only [Complex.ofReal_one,mul_one] using hZ₁P ⟨q,hq.1⟩)).1
    have hRe := Complex.abs_re_le_norm z
    rw [positiveCurveExtension_of_pos Z₁ _ hq.1]
    linarith only [(abs_le.mp (hRe.trans hNorm)).1,hLine]
  have hLeft₂ (q : ℝ) (hq : q ∈ Ioo 0 Q) :
      cL < (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) q).re := by
    let z := Z₂ ⟨q,hq.1⟩
    have hNorm := (dyson_band_small_phase_point_commonCap_bounds x ht hv₁ hMass₁ hGraph₁ k
      (hBands.1.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) hP hN hT hInv haCap
      (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hq.1.le hq.2.le (hZ₂U ⟨q,hq.1⟩)
      (by simpa only [Complex.ofReal_one,mul_one] using hZ₂P ⟨q,hq.1⟩)).1
    have hRe := Complex.abs_re_le_norm z
    rw [positiveCurveExtension_of_pos Z₂ _ hq.1]
    linarith only [(abs_le.mp (hRe.trans hNorm)).1,hLine]
  obtain ⟨hI,hB⟩ := dyson_halfPhase_window_original_graph_residue_phase_core_integrable_bound x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv ha hb hShift GB hGraph hEven
    W Z₁ Z₂ hWU hZ₁U hZ₂U hWP hZ₁P hZ₂P hLeft₁ hLeft₂ eW f₁ f₂
  refine ⟨hI,hB.trans ?_⟩
  have hP0 : 0 < P := by linarith only [hP]
  have hExp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (hExp.trans (by linarith only [hP]))
  have hPi : 2*Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
  have h := mul_le_mul_of_nonneg_right hPi
    (show 0 ≤ 3000000+300000000000*Real.log P by positivity)
  nlinarith only [h,hLog]

end
end AggarwalHuang
