import AggarwalHuang.MorseTubeBumpNegativeAxis
import AggarwalHuang.DysonMorseNegativeProjectionTransfer
import AggarwalHuang.DysonContourArcs

/-! # The actual signed-bump tube stays left of the neighboring descent graph -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem dysonMorse_bumped_connector_left_of_neighbor_graph {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hr : 0 < r) (hSmall : 8*r ≤ v₁/400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r/100)
    {c z : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u₁ v₁*c^2=(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (hz : ‖z+(r:ℂ)‖ ≤ r/10) (U : DysonContourArc 0 1)
    (hBall : ∀ q ∈ Icc (0:ℝ) 1,U.path q ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hUpper : ∀ q ∈ Icc (0:ℝ) 1,0 < (U.path q).im)
    (hDistance : ∀ q ∈ Icc (0:ℝ) 1,‖U.path q-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*r)
    (hCoordinate : ∀ q ∈ Icc (0:ℝ) 1,
      dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)/c=morseTubeConvexSignedBump r z q)
    (GB : VerticalGraph)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (hEndLeft : (U.path 1).re < (GB.path (U.path 1).im).re) :
    ∀ q ∈ Icc (0:ℝ) 1,(U.path q).re < (GB.path (U.path q).im).re := by
  let H₁ := dysonSaddleHessian x u₁ v₁
  let H₂ := dysonSaddleHessian x u₂ v₂
  have hH₁ : 0 < ‖H₁‖ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₂ : 0 < ‖H₂‖ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hCenterSmall : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/72 := by
    linarith only [hCenters,hSmall,hv₁]
  have hHessian := norm_nearby_dysonSaddleHessian_sub_le_one_eighth x ht hv₁ hv₂ hMass₁ hMass₂ hCenterSmall
  let e := c*halfLogRoot (H₁/H₂)
  have hCompatible := nearby_quadratic_direction_properties (norm_pos_iff.mp hH₁) (norm_pos_iff.mp hH₂)
    hHessian hc hDirection
  change H₂*e^2=(‖H₁‖:ℂ) ∧ ‖e-c‖ ≤ (1/7:ℝ) ∧ ‖e‖ ≤ (8/7:ℝ) at hCompatible
  have he : e ≠ 0 := by
    intro he
    have h := hCompatible.2.1
    rw [he,zero_sub,norm_neg,hc] at h
    norm_num at h
  have hHeight : v₁-v₂ ≤ r/100 := by
    have h := (Complex.abs_im_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)).trans hCenters
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at h
    linarith only [(abs_le.mp h).1]
  have hBallB (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      U.path q ∈ Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400) := by
    have h := norm_sub_le_norm_sub_add_norm_sub (U.path q)
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    rw [norm_sub_rev (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)] at h
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [h,hDistance q hq,hCenters,hSmall,hHeight,hr]
  have hProjection (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      (dysonSaddleMorseCoordinate x t u₂ v₂ (U.path q)/e).re ≤ -r/8 := by
    have hAxis : ‖dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)+(r:ℂ)*c‖ ≤ r/8 := by
      have hNear := morseTubeConvexSignedBump_near_negative_axis hr hz q hq
      have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
      rw [←hCoordinate q hq] at hNear
      have hEq : dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)+(r:ℂ)*c=
          (dysonSaddleMorseCoordinate x t u₁ v₁ (U.path q)/c+(r:ℂ))*c := by field_simp
      rw [hEq,norm_mul,hc,mul_one]
      exact hNear
    exact dysonMorse_negative_projection_transfer x ht hv₁ hv₂ hMass₁ hMass₂ hr hc hCompatible.2.1
      hCenters (hBall q hq) (hBallB q hq) hAxis
  have hNo (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (U.path q).re ≠ (GB.path (U.path q).im).re := by
    intro heq
    have hPoint : U.path q=GB.path (U.path q).im := Complex.ext heq (GB.im_path _).symm
    have hPhase := hGB (U.path q).im (hUpper q hq)
    rw [←hPoint] at hPhase
    have hZero := dysonMorseCoordinate_descent_real_projection_eq_zero_of_positive_direction x ht hv₂ hMass₂
      hH₁ he hCompatible.1 (hBallB q hq) hPhase.1 hPhase.2
    have h := hProjection q hq
    rw [hZero] at h
    linarith only [h,hr]
  let Δ := fun q : ℝ => -((U.path q).re-(GB.path (U.path q).im).re)
  have hCont : ContinuousOn Δ (Icc (0:ℝ) 1) := ((Complex.continuous_re.comp_continuousOn U.continuousOn_path).sub
    ((Complex.continuous_re.comp GB.continuous_path).comp_continuousOn
      (Complex.continuous_im.comp_continuousOn U.continuousOn_path))).neg
  have hEnd : 0 < Δ 1 := by dsimp only [Δ];linarith only [hEndLeft]
  intro q hq
  by_contra hBad
  have hStart : Δ q ≤ 0 := by dsimp only [Δ];linarith only [le_of_not_gt hBad]
  obtain ⟨q₀,hq₀,hZero⟩ := intermediate_value_Icc hq.2
    (hCont.mono (fun y hy => ⟨hq.1.trans hy.1,hy.2⟩))
    (show (0:ℝ) ∈ Icc (Δ q) (Δ 1) from ⟨hStart,hEnd.le⟩)
  have hEq : (U.path q₀).re=(GB.path (U.path q₀).im).re := by
    dsimp only [Δ] at hZero
    linarith only [hZero]
  exact hNo q₀ ⟨hq.1.trans hq₀.1,hq₀.2⟩ hEq

end
end AggarwalHuang
