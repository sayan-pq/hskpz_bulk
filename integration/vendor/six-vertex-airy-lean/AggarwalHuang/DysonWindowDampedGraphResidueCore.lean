import AggarwalHuang.DysonDampedGraphResidueTinyCore
import AggarwalHuang.DysonTinyPhaseMorseFrame

/-! # The actual half-phase window constructs the damped graph--residue inner core bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_halfPhase_window_damped_graph_residue_core_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ P q₀ : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ r,0 < (Z r).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (hq₀ : 0 ≤ q₀) (hqP₀ : q₀ ≤ (P^2)⁻¹)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q₀:ℂ))
    (hLeft : z₀.re ≤ u₁-dysonResidueRadialCutoff x u₁ v₁ P/4) :
    let Q := (P^2)⁻¹/10000
    let F := dysonDampedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) z₀
    IntegrableOn F (Ioo 0 Q ×ˢ Ioo 0 Q) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 Q ×ˢ Ioo 0 Q,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 202500*Real.pi := by
  intro Q F
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨- ,R,hBand₂,hBand₁⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP hN hT hInv hOrder hWindow₂ hWindow₁ hShift
  obtain ⟨-,-,hCentersRaw⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP1 hN hInv hOrder hWindow₂ hWindow₁
  have hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| := by
    simpa only [abs_sub_comm] using hCentersRaw
  obtain ⟨T⟩ := exists_dysonTinyPhaseMorseFrame_of_frame x ht hv₁ hMass₁ hP hInv R hShift.le hCenters
  have hStrict : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁ := by
    apply lt_of_le_of_ne hOrder
    intro h
    rw [h,sub_self,abs_zero] at hShift
    have hPos : 0 < (10000*P^10)⁻¹ := by positivity
    linarith only [hShift,hPos]
  have hBudget : T.base.coefficient*T.radius^2/2 ≤ (P^2)⁻¹/1000 := by
    rw [T.phase_scale]
    have hε : 0 < (P^2)⁻¹ := by positivity
    linarith only [hε]
  obtain ⟨hI,hB⟩ := dyson_damped_graph_residue_tiny_phase_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k k hBand₁ hBand₂ T.base.leftChart T.base.rightChart T.base.left_map T.base.right_map
    T.base.left_source T.base.right_source T.base.left_target T.base.right_target T.base.left_unit
    T.base.directions_near T.base.right_norm T.base.coefficient_pos T.base.left_hessian T.base.right_hessian
    T.radius_pos T.local_left T.local_right T.centers W Z hWU hZU hWP hZP
    hP hN hT hInv ha hb hShift.le hStrict hz₀ hq₀ hqP₀ hEndpoint hCenters hLeft hBudget
  rw [T.phase_scale] at hI hB
  exact ⟨hI,hB⟩

end
end AggarwalHuang
