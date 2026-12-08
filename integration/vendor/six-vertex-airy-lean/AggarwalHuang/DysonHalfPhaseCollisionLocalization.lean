import AggarwalHuang.DysonNearbyAscentCollisionLocalization
import AggarwalHuang.DysonLocalFarMorseFrames

/-! # The actual half-phase observation window localizes all core collisions -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 2000000

theorem exists_dysonLocalFarMorseFrame_with_collision_localization {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹) :
    ∃ F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P,
      ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ F.radius ∧
      ∀ (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
        (z : ℂ) (q y : ℝ),
        0 ≤ q → q ≤ (P^2)⁻¹ → 0 < z.im →
        finiteDysonPhase t b x z=
          finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ) →
        D.graph.path y=z →
        y ∈ (fun p : ℝ => (dysonMorseRay F.leftChart F.leftDirection p).im) ''
          Ioo (-(10*F.radius)) (10*F.radius) := by
  obtain ⟨F,_,_,hBand₂⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨_,_,hDist⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hInv hab ha hb
  have hDist' : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 8*P*|a-b| := by
    simpa only [norm_sub_rev] using hDist
  have hκ : F.coefficient ≤ 2*P := by
    rw [F.coefficient_eq]
    exact (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInv (by norm_num))
  have hWindow : |a-b| ≤ (10000*P^10)⁻¹ := by
    rw [abs_sub_comm]
    exact hShift.le
  have hCenters := norm_centers_le_morse_phase_radius_of_polynomial_window hP1 (le_refl P)
    F.radius_pos.le hκ F.scale hWindow hDist'
  refine ⟨F,hCenters,?_⟩
  intro D z q y hq hqMax hzUpper hPhase hPoint
  have hBand₂' : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x
      (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| < 1/2 := by
    rw [hGraph₂]
    exact hBand₂.trans_lt (by norm_num)
  have hr₁ : F.radius ≤ v₁/6400 := by
    linarith only [F.local_left,F.radius_pos]
  have hr₂ : F.radius ≤ v₂/6400 := by
    linarith only [F.local_right,F.radius_pos]
  apply D.height_mem_morseRay_image_of_nearby_ascent hv₂ hMass₂ k hBand₂'
    F.leftChart F.rightChart F.left_map F.right_map F.left_source F.right_source F.right_target
    F.coefficient_pos F.left_hessian F.right_hessian F.left_unit F.right_norm F.radius_pos
    hr₁ hr₂ hCenters hq
  · rw [F.scale]
    exact hqMax
  · exact hzUpper
  · rw [hGraph₂]
    exact hPhase
  · exact hPoint

end
end AggarwalHuang
