import AggarwalHuang.DysonLocalFarMorseFrames
import AggarwalHuang.DysonTinyPhaseLeftEndpointGap

/-! # A source-constructed compatible Morse box below the tiny phase cutoff -/
namespace AggarwalHuang
open Complex Set
noncomputable section

structure DysonTinyPhaseMorseFrame {n : ℕ} (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ P : ℝ) where
  base : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P
  radius : ℝ
  radius_eq : radius=dysonResidueRadialCutoff x u₁ v₁ P/100
  radius_pos : 0 < radius
  phase_scale : base.coefficient*radius^2/2=(P^2)⁻¹/10000
  local_left : radius ≤ v₁/6400
  local_right : radius ≤ v₂/6400
  centers : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ radius

set_option maxHeartbeats 1000000 in
theorem exists_dysonTinyPhaseMorseFrame_of_frame {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|) :
    Nonempty (DysonTinyPhaseMorseFrame x t u₁ v₁ u₂ v₂ P) := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hUpper : F.coefficient ≤ 2*P := by
    rw [F.coefficient_eq]
    exact (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by
      rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ) ≤ 2))
  have hSmall := polynomial_window_centers_le_phase_radius_div_hundred hP1 F.radius_pos.le
    hUpper F.scale hShift hCenters
  have hR : F.radius=dysonResidueRadialCutoff x u₁ v₁ P := by
    rw [F.radius_eq,F.coefficient_eq]
    rfl
  refine ⟨{
    base := F
    radius := F.radius/100
    radius_eq := by rw [hR]
    radius_pos := div_pos F.radius_pos (by norm_num)
    phase_scale := ?_
    local_left := ?_
    local_right := ?_
    centers := hSmall }⟩
  · calc
      F.coefficient*(F.radius/100)^2/2=(F.coefficient*F.radius^2/2)/10000 := by ring
      _ = _ := by rw [F.scale]
  · have h := F.local_left
    linarith only [h,F.radius_pos]
  · have h := F.local_right
    linarith only [h,F.radius_pos]


set_option maxHeartbeats 1100000 in
theorem exists_dysonTinyPhaseMorseFrame_of_halfPhase_window {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v u₁ v₁ u₂ v₂ a b P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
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
    ∃ _F : DysonTinyPhaseMorseFrame x t u₁ v₁ u₂ v₂ P,
      |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨F,_R,hBand₁,hBand₂⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
  obtain ⟨-,-,hPoint⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP1 hN hInv hab ha hb
  have hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| := by
    rw [hGraph₁,hGraph₂]
    simpa only [norm_sub_rev] using hPoint
  have hWindow : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [hGraph₁,hGraph₂,abs_sub_comm]
    exact hShift.le
  obtain ⟨T⟩ := exists_dysonTinyPhaseMorseFrame_of_frame x ht hv₁ hMass₁ hP hInv F hWindow hCenters
  exact ⟨T,hBand₁,hBand₂⟩

end
end AggarwalHuang
