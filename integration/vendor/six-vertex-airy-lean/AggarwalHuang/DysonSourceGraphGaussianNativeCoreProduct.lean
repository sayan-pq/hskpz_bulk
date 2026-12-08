import AggarwalHuang.DysonGraphGaussianNativeCoreProduct
import AggarwalHuang.DysonHalfPhaseCollisionLocalization
import AggarwalHuang.DysonResidueRadialCutoff

/-! # Source-window Gaussian graph products on a native radial core -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_graph_gaussian_native_core_product_integrable_of_halfPhase_window {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (S : ℝ → ℂ) (hS : Continuous S) (hDerivCont : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (Egraph Eden : ℝ) :
    let R := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ e f : Bool,Integrable
      (dysonGraphColoredGaussianSinglePoleNativeProduct x t Egraph Eden D.graph S e f)
      ((volume : Measure ℝ).prod (volume.restrict (Icc (-R) R))) := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hData : ∃ F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P,
      |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 8*P*|a-b| := by
    rcases le_total a b with hab | hba
    · obtain ⟨F,_,hBand₁,hBand₂⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
        hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
      obtain ⟨_,_,hDist⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
        hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hInv hab ha hb
      exact ⟨F,hBand₁,hBand₂,by simpa only [norm_sub_rev] using hDist⟩
    · have hShift' : |a-b|=(10000*P^10)⁻¹ := by rwa [abs_sub_comm]
      obtain ⟨_,F,hBand₂,hBand₁⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
        hv₂ hv₁ hMass₂ hMass₁ hGraph₂ hGraph₁ hP hN hT hInv hba hb ha hShift'
      obtain ⟨_,_,hDist⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
        hv₂ hv₁ hMass₂ hMass₁ hGraph₂ hGraph₁ hP1 hN hInv hba hb ha
      exact ⟨F,hBand₁,hBand₂,by simpa only [abs_sub_comm] using hDist⟩
  obtain ⟨F,hBand₁,hBand₂,hDist⟩ := hData
  have hBand₁' : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x
      (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| < 1/2 := by
    rw [hGraph₁];exact hBand₁.trans_lt (by norm_num)
  have hBand₂' : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x
      (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| < 1/2 := by
    rw [hGraph₂];exact hBand₂.trans_lt (by norm_num)
  have hκ : F.coefficient ≤ 2*P := by
    rw [F.coefficient_eq]
    exact (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInv (by norm_num))
  have hWindow : |a-b| ≤ (10000*P^10)⁻¹ := by rw [abs_sub_comm];exact hShift.le
  have hCenters := norm_centers_le_morse_phase_radius_of_polynomial_window hP1 (le_refl P)
    F.radius_pos.le hκ F.scale hWindow hDist
  obtain ⟨hR,hRScale⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ (show 0 < P by linarith only [hP])
  have hDirection₂ : dysonSaddleHessian x u₂ v₂*(I*F.rightDirection)^2=(F.coefficient:ℂ) := by
    calc
      _= -(dysonSaddleHessian x u₂ v₂*F.rightDirection^2) := by rw [mul_pow,I_sq];ring
      _=_ := by rw [F.right_hessian];ring
  have hSmall : ‖dysonSaddleHessian x u₂ v₂‖*(dysonResidueRadialCutoff x u₂ v₂ P)^2/2 ≤
      F.coefficient*(10*F.radius)^2/2 := by
    rw [hRScale]
    nlinarith only [F.scale,inv_nonneg.mpr (sq_nonneg P)]
  apply D.colored_gaussian_native_core_product_integrable x ht hv₁ hv₂ hMass₁ hMass₂ k hBand₁'
    F.leftChart F.rightChart F.left_map F.right_map F.left_source F.right_source F.left_target F.right_target
    F.left_unit F.directions_near F.right_norm F.coefficient_pos F.left_hessian
    (mul_pos (by norm_num) F.radius_pos) F.local_left F.local_right F.centers k hBand₂' hDirection₂
    S hS hUpper hPhase hR hSmall hDerivCont Egraph Eden
  intro y r hr hPoint
  have hrSq : r^2 ≤ (dysonResidueRadialCutoff x u₂ v₂ P)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg r) hR.le).mpr (abs_le.mpr hr)
  have hq : 0 ≤ ‖dysonSaddleHessian x u₂ v₂‖*r^2/2 := by positivity
  have hqMax : ‖dysonSaddleHessian x u₂ v₂‖*r^2/2 ≤ F.coefficient*F.radius^2/2 := by
    rw [F.scale,←hRScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrSq (norm_nonneg _)) (by norm_num)
  exact D.height_mem_morseRay_image_of_nearby_ascent hv₂ hMass₂ k hBand₂'
    F.leftChart F.rightChart F.left_map F.right_map F.left_source F.right_source F.right_target
    F.coefficient_pos F.left_hessian F.right_hessian F.left_unit F.right_norm F.radius_pos
    (by linarith only [F.local_left,F.radius_pos]) (by linarith only [F.local_right,F.radius_pos])
    hCenters hq hqMax (hUpper r) (hPhase r) hPoint

end
end AggarwalHuang
