import AggarwalHuang.DysonMorseGraphResidueJumpBound

/-! # The actual source window constructs the reversed graph–residue jump core -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem exists_dysonMorse_graph_residue_jump_core_of_halfPhase_window {m : ℕ}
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
    (hShift : |b-a|=(10000*P^10)⁻¹) (GB : VerticalGraph)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t b x (GB.path y)).im=(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t b x (GB.path y)).re ≤ (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re)
    (hEven : ∀ y,(GB.path (-y)).re=(GB.path y).re) :
    ∃ F : DysonLocalFarMorseFrame x t u₂ v₂ u₁ v₁ P,∀ eW f₁ f₂ : Bool,
      let K := dysonMorseSignedGraphResidueJumpKernel x GB t a b F.leftChart F.rightChart
        F.leftDirection F.rightDirection eW f₁ f₂
      let μ := (volume : Measure ℝ).restrict (Icc (-(10*F.radius)) (10*F.radius))
      Integrable K (μ.prod (μ.prod μ)) ∧
        (∫ p,‖K p‖ ∂μ.prod (μ.prod μ)) ≤ 300000000000*Real.log P := by
  obtain ⟨_F,R,-,-⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
  refine ⟨R,?_⟩
  intro eW f₁ f₂
  have hShift' : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹ := by
    rw [hGraph₁,hGraph₂,abs_sub_comm]
    exact hShift
  have h := dysonMorse_signed_graph_residue_jump_integrable_integral_norm_le_log x ht hv₂ hv₁ hMass₂ hMass₁
    hP hN hT R hShift' GB (by simpa only [hGraph₂] using hGB) hEven eW f₁ f₂
  simpa only [hGraph₁,hGraph₂] using h

end
end AggarwalHuang
