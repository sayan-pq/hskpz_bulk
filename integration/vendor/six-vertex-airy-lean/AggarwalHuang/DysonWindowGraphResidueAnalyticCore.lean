import AggarwalHuang.DysonMorseGraphResidueAnalyticIntegral
import AggarwalHuang.DysonLocalFarMorseFrames

/-! # Actual half-phase source windows construct the analytic graph–residue core bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1300000

theorem dysonLocalFarMorseFrame_analytic_phase_budgets {n : ℕ}
    (x : Fin n → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ} (hP : 1000000 ≤ P)
    (F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P) :
    ‖dysonSaddleHessian x u₁ v₁‖*(4*(10*F.radius))^2 ≤ 1/10 ∧
      ‖dysonSaddleHessian x u₂ v₂‖*(4*(10*F.radius))^2 ≤ 1/10 := by
  have hP0 : 0 < P := by linarith only [hP]
  have hCut : 6400*(P^2)⁻¹ ≤ 1/10 := by
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP,sq_nonneg (P-1000000)]
  have hDir := congrArg norm F.right_hessian
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos F.coefficient_pos] at hDir
  have hLower := norm_direction_lower_of_near_unit F.left_unit F.directions_near
  have hSq : (36/49:ℝ) ≤ ‖F.rightDirection‖^2 := by
    nlinarith only [hLower,sq_nonneg (‖F.rightDirection‖-6/7)]
  have hRight : ‖dysonSaddleHessian x u₂ v₂‖ ≤ 2*F.coefficient := by
    have h := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u₂ v₂))
    nlinarith only [h,hDir,F.coefficient_pos]
  have hScale := F.scale
  have hLeft : ‖dysonSaddleHessian x u₁ v₁‖*(4*(10*F.radius))^2=3200*(P^2)⁻¹ := by
    rw [←F.coefficient_eq]
    nlinarith only [hScale]
  have hRightMul := mul_le_mul_of_nonneg_right hRight (sq_nonneg (4*(10*F.radius)))
  constructor
  · rw [hLeft]
    have hε : 0 ≤ (P^2)⁻¹ := inv_nonneg.mpr (sq_nonneg P)
    linarith only [hCut,hε]
  · rw [←F.coefficient_eq] at hLeft
    nlinarith only [hRightMul,hLeft,hCut]

theorem exists_dysonMorse_graph_residue_analytic_core_of_halfPhase_window {m : ℕ}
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
    (hShift : |b-a|=(10000*P^10)⁻¹) (GB : VerticalGraph) :
    ∃ F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P,
      let K := dysonMorseGraphResidueAnalyticKernel x GB t a b F.leftChart F.rightChart
        F.leftDirection F.rightDirection
      let μ := (volume : Measure ℝ).restrict (Icc (-(10*F.radius)) (10*F.radius))
      Integrable K (μ.prod (μ.prod μ)) ∧ (∫ p,‖K p‖ ∂μ.prod (μ.prod μ)) ≤ 2000000 := by
  obtain ⟨F,_R,-,-⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
  obtain ⟨hB₁,hB₂⟩ := dysonLocalFarMorseFrame_analytic_phase_budgets x hP F
  refine ⟨F,?_⟩
  have h := dysonMorse_graph_residue_analytic_integrable_integral_norm_le x ht hv₁ hv₂ hMass₁ hMass₂
    F.leftChart F.rightChart F.left_map F.right_map F.left_source F.right_source F.left_target F.right_target
    F.left_unit F.directions_near F.right_norm (mul_pos (by norm_num : (0:ℝ) < 10) F.radius_pos)
    F.local_left F.local_right F.centers GB hB₁ hB₂
  simpa only [hGraph₁,hGraph₂] using h

end
end AggarwalHuang
