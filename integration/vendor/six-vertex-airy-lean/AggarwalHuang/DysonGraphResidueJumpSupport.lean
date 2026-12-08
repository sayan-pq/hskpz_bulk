import AggarwalHuang.DysonDoubleGraphCutJump
import AggarwalHuang.DysonGraphResidueAnalyticPointKernel

/-! # The actual single graph-cut jump excludes a triple-pole collision -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 900000

theorem dyson_ascent_distance_from_descent_level_wide {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {z w : ℂ}
    (hSmall : ‖z-stieltjesSpectralPoint u v‖ ≤ v/800)
    (hZI : (finiteDysonPhase t (dysonGraphEdge t x u v) x z).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hZR : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x z).re)
    (hWI : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hWR : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re) :
    ‖z-stieltjesSpectralPoint u v‖ ≤ 3*‖z-w‖ := by
  by_cases hFar : v/800 ≤ ‖z-w‖
  · nlinarith only [hSmall,hFar,norm_nonneg (z-w)]
  have hNear : ‖z-w‖ < v/800 := lt_of_not_ge hFar
  have hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm];linarith only [hSmall,hv])
  have hw : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) := by
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    have hTri := norm_sub_le_norm_sub_add_norm_sub w z (stieltjesSpectralPoint u v)
    rw [norm_sub_rev w z] at hTri
    linarith only [hTri,hSmall,hNear,hv]
  exact (dysonMorse_ascent_descent_distance_in_chart x ht hv hMass hz hw hZI hZR hWI hWR).1

theorem dyson_graph_residue_cut_jump_localizes {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G : VerticalGraph)
    (hG : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    {w z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    (hSmall₁ : ‖z₁-stieltjesSpectralPoint u₂ v₂‖ ≤ v₂/800)
    (hSmall₂ : ‖z₂-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/800)
    (hZI₁ : (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₁).im=
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im)
    (hZR₁ : (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₁).re)
    (hZI₂ : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₂).im=
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im)
    (hZR₂ : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₂).re)
    (hWI : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im)
    (hWR : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hJump : verticalGraphCutValue G z₁-verticalGraphCutValue G z₂ ≠ 0) :
    let R := max ‖w-z₂‖ ‖z₁-z₂‖
    ‖w-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*R ∧
      ‖z₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 3*R ∧
      ‖z₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*R ∧
      ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 7*R ∧
      |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ 14*R := by
  intro R
  have hOwn := dyson_ascent_distance_from_descent_level_wide x ht hv₁ hMass₁ hSmall₂ hZI₂ hZR₂ hWI hWR
  rw [norm_sub_rev z₂ w] at hOwn
  obtain ⟨p,hp,hP,hNear,_⟩ := G.exists_upper_point_of_cut_change hz₁ hz₂
    ((verticalGraphCutValue_sub_ne_zero_iff G z₁ z₂).mp hJump)
  have hPhase := hG p.im hp
  rw [hP] at hPhase
  have hOther := (dyson_ascent_distance_from_descent_level_wide x ht hv₂ hMass₂ hSmall₁ hZI₁ hZR₁ hPhase.1 hPhase.2).trans
    (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev z₁ p] using hNear) (by norm_num : (0:ℝ) ≤ 3))
  have hX : ‖w-z₂‖ ≤ R := le_max_left _ _
  have hY : ‖z₁-z₂‖ ≤ R := le_max_right _ _
  have hZ₂ : ‖z₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 3*R := by linarith only [hOwn,hX]
  have hZ₁ : ‖z₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*R := by linarith only [hOther,hY]
  have hW : ‖w-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*R := by
    have h := norm_sub_le_norm_sub_add_norm_sub w z₂ (stieltjesSpectralPoint u₁ v₁)
    linarith only [h,hZ₂,hX]
  have hCenter : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 7*R := by
    have hOne := norm_sub_le_norm_sub_add_norm_sub (stieltjesSpectralPoint u₁ v₁) z₂ (stieltjesSpectralPoint u₂ v₂)
    have hTwo := norm_sub_le_norm_sub_add_norm_sub z₂ z₁ (stieltjesSpectralPoint u₂ v₂)
    rw [norm_sub_rev (stieltjesSpectralPoint u₁ v₁) z₂] at hOne
    rw [norm_sub_rev z₂ z₁] at hTwo
    linarith only [hOne,hTwo,hZ₂,hZ₁,hY]
  have hLip := abs_boundaryObservation_sub_le_two_re_subordination_sub
    (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
  rw [stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁,stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂] at hLip
  have hRe := Complex.abs_re_le_norm (stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂)
  simp only [Complex.sub_re] at hRe
  exact ⟨hW,hZ₂,hZ₁,hCenter,by linarith only [hLip,hRe,hCenter]⟩

end
end AggarwalHuang
