import AggarwalHuang.DysonDoubleGraphCutJump
import AggarwalHuang.DysonRadialMorseCoordinateNorm

/-! # One graph-cut jump controls the own radial coordinate and the mixed projection -/

namespace AggarwalHuang
open Set Complex
noncomputable section

theorem dyson_single_graph_cut_radial_projection_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (G : VerticalGraph)
    (hG : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hR : ‖dysonSaddleHessian x u v‖*r^2/2 ≤ (P^2)⁻¹)
    {w d : ℂ} (hd : ‖d‖=1) (hWU : 0 < w.im)
    (hW : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hJump : ((G.path (S r).im).re < (S r).re) ≠ ((G.path w.im).re < w.re)) :
    |r| ≤ 4*‖S r-w‖ ∧
      |(dysonSaddleMorseCoordinate x t u v w/d).re| ≤ 6*‖S r-w‖ := by
  let C := dysonSaddleMorseCoordinate x t u v
  let s := stieltjesSpectralPoint u v
  obtain ⟨hCoord,hSmall⟩ := norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv hMass k hBand
    hP S hUpper hPhase hR
  obtain ⟨p,hp,hPath,hDistance,-⟩ := G.exists_upper_point_of_cut_change (hUpper r) hWU hJump
  have hDesc := hG p.im hp
  rw [hPath] at hDesc
  have hZI : (finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x s).im := by
    dsimp only [s]
    rw [hPhase];simp only [Complex.add_im,Complex.ofReal_im,add_zero]
  have hZR : (finiteDysonPhase t (dysonGraphEdge t x u v) x s).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)).re := by
    dsimp only [s]
    rw [hPhase];simp only [Complex.add_re,Complex.ofReal_re]
    have hq0 : 0 ≤ ‖dysonSaddleHessian x u v‖*r^2/2 := by positivity
    linarith only [hq0]
  have hDisplace := (dyson_small_ascent_distance_from_descent_level x ht hv hMass hSmall
    hZI hZR hDesc.1 hDesc.2).trans (mul_le_mul_of_nonneg_left
      (by simpa only [norm_sub_rev (S r) p] using hDistance) (by norm_num : (0:ℝ) ≤ 3))
  have hC : ‖C (S r)‖ ≤ 4*‖S r-w‖ :=
    norm_dysonMorseCoordinate_le_four_gap x ht hv hMass hSmall hDisplace (norm_nonneg _)
  have hS : S r ∈ Metric.ball s (v/400) := Metric.mem_ball.mpr (by
    rw [dist_eq_norm];linarith only [hSmall,hv])
  have hLip := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hS hW).1
  change ‖C w-C (S r)‖ ≤ (9/8:ℝ)*‖w-S r‖ at hLip
  rw [norm_sub_rev w (S r)] at hLip
  have hTri := norm_add_le (C w-C (S r)) (C (S r))
  rw [sub_add_cancel] at hTri
  have hProjection := Complex.abs_re_le_norm (C w/d)
  rw [norm_div,hd,div_one] at hProjection
  refine ⟨?_,?_⟩
  · change ‖C (S r)‖=|r| at hCoord
    rw [←hCoord]
    exact hC
  · change |(C w/d).re| ≤ 6*‖S r-w‖
    linarith only [hProjection,hTri,hLip,hC,norm_nonneg (S r-w)]

end
end AggarwalHuang
