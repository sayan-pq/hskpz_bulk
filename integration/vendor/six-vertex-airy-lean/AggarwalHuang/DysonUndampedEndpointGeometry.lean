import AggarwalHuang.DysonUndampedSignedKernel
import AggarwalHuang.DysonAscentEndpointLogGeometry
import AggarwalHuang.DysonSumCutScaledPairLogBound

/-! # Actual shifted-log geometry for principal endpoint kernels -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_undamped_endpoint_log_geometry {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) :
    let c := (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀-
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)).re
    ((P^2)⁻¹/2 ≤ c ∧ c ≤ 2*(P^2)⁻¹ ∧ 0 < c ∧ c ≤ 1) ∧
    ∀ (q r : Ioi (0:ℝ)),r.val ≠ c → ∀ e f : Bool,
      ‖rationalArmLogCut (dysonConjugateIf e (W q)) (dysonConjugateIf f (Z r)) z₀‖ ≤
        5*dysonNearFarLogConstant P+22*(q.val+r.val)+|Real.log (|r.val-c|)| := by
  intro c
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε := inverse_square_phase_cutoff_mem hP1
  have hC := (dysonNearFarLogConstant_bounds (show 2 ≤ P by linarith only [hP])).1
  obtain ⟨hc,hVLogs⟩ := dyson_ascent_neighbor_endpoint_log_geometry x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha
    (by simpa only [abs_sub_comm] using hShift) hz₀ hZ₀ Z hZUpper hZPhase hZEndpoint
  refine ⟨hc,?_⟩
  intro q r hOff e f
  have hq : 0 < q.val := q.prop
  have hr : 0 < r.val := r.prop
  have hPhase (q : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    rw [hWPhase];push_cast;ring
  have hHeight := dyson_band_global_steep_branch_height_lower_bound x ht hv₁ hMass₁ k₁
    (hBand₁.trans (by norm_num)) (Or.inr rfl) W hWUpper hPhase hWEndpoint q
  have hwIm : Real.sqrt t/8*Real.exp (-4*q.val) ≤ (W q).im := by
    have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4*q.val))
    nlinarith only [hHeight,h]
  have hCoreHeight := dyson_small_ascent_point_half_height x ht hv₂ hMass₂ k₂ hBand₂ hP hε.1.le le_rfl hz₀ hZ₀
  have hCoreHalf : Real.sqrt t/8*Real.exp (-4*(P^2)⁻¹) ≤ z₀.im :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ Real.sqrt t/8)
      (Real.exp_le_one_iff.mpr (by nlinarith only [hε.1]))).trans hCoreHeight
  have hWc : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+(((-1:ℝ)*q.val:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hWPhase q
  have hZc : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)-(((-1:ℝ)*(P^2)⁻¹:ℝ):ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ₀
  have hOpp := dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift q.prop.le hε.1.le
    (by linarith only [hq] : (P^2)⁻¹ ≤ q.val+(P^2)⁻¹)
    (by norm_num : |(-1:ℝ)|=1) hWc hZc hwIm hCoreHalf
  simp only [Complex.star_def] at hOpp
  have hWDiff : |Real.log ‖W q-z₀‖-Real.log ‖W q-conj z₀‖| ≤ dysonNearFarLogConstant P+11*q.val := by
    have hLog : Real.log (‖W q-conj z₀‖/‖W q-z₀‖)=
        Real.log ‖W q-conj z₀‖-Real.log ‖W q-z₀‖ := Real.log_div hOpp.2.1.ne' hOpp.1.ne'
    rw [hLog,abs_sub_comm] at hOpp
    dsimp only [dysonNearFarLogConstant]
    linarith only [hOpp.2.2,hε.2]
  have hVL := hVLogs r hOff
  have hVDiff := (abs_sub (Real.log ‖Z r-z₀‖) (Real.log ‖Z r-conj z₀‖)).trans (add_le_add hVL.1 hVL.2)
  have hCut := norm_rationalArmLogCut_conjugateIf_le_log_differences (W q) (Z r) z₀ e f
  have hπ : Real.pi ≤ 4 := Real.pi_lt_four.le
  dsimp only [c]
  linarith only [hCut,hWDiff,hVDiff,hC,hπ,hq,hr]

end
end AggarwalHuang
