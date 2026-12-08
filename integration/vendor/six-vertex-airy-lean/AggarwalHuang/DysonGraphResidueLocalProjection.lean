import AggarwalHuang.DysonGraphResidueJumpSupport
import AggarwalHuang.DysonSingleCutMixedMorseIntegral
import AggarwalHuang.DysonMorseCyclePhaseWeight

/-! # The actual single-cut ascent pole has a translated planar majorant -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_graph_cut_morse_norm_projection_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : VerticalGraph)
    (hG : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    {z w d : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hd : ‖d‖=1)
    (hSmall : ‖z-stieltjesSpectralPoint u v‖ ≤ v/800)
    (hW : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hZI : (finiteDysonPhase t (dysonGraphEdge t x u v) x z).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hZR : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x z).re)
    (hJump : verticalGraphCutValue G z-verticalGraphCutValue G w ≠ 0) :
    ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 4*‖z-w‖ ∧
      |(dysonSaddleMorseCoordinate x t u v w/d).re| ≤ 6*‖z-w‖ := by
  let C := dysonSaddleMorseCoordinate x t u v
  let s := stieltjesSpectralPoint u v
  obtain ⟨p,hp,hPath,hDistance,_⟩ := G.exists_upper_point_of_cut_change hz hw
    ((verticalGraphCutValue_sub_ne_zero_iff G z w).mp hJump)
  have hDesc := hG p.im hp
  rw [hPath] at hDesc
  have hDisplace := (dyson_ascent_distance_from_descent_level_wide x ht hv hMass hSmall hZI hZR hDesc.1 hDesc.2).trans
    (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev z p] using hDistance) (by norm_num : (0:ℝ) ≤ 3))
  have hZ : z ∈ Metric.ball s (v/400) := Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    linarith only [hSmall,hv])
  have hS : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
  have hC0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  change C s=0 at hC0
  have hNorm := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hZ hS).1
  change ‖C s-C z‖ ≤ (9/8:ℝ)*‖s-z‖ at hNorm
  rw [hC0,zero_sub,norm_neg,norm_sub_rev s z] at hNorm
  have hC : ‖C z‖ ≤ 4*‖z-w‖ := by linarith only [hNorm,hDisplace,norm_nonneg (z-w)]
  have hLip := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hZ hW).1
  change ‖C w-C z‖ ≤ (9/8:ℝ)*‖w-z‖ at hLip
  rw [norm_sub_rev w z] at hLip
  have hTri := norm_add_le (C w-C z) (C z)
  rw [sub_add_cancel] at hTri
  have hRe := Complex.abs_re_le_norm (C w/d)
  rw [norm_div,hd,div_one] at hRe
  exact ⟨hC,by linarith only [hRe,hTri,hLip,hC,norm_nonneg (z-w)]⟩

theorem exists_dyson_single_cut_ascent_planar_majorant {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hDir : dysonSaddleHessian x u₁ v₁*d^2= -(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (G : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re) :
    ∃ β ∈ Icc (-ρ) ρ,∀ p ∈ Icc (-ρ) ρ,∀ q ∈ Icc (-ρ) ρ,
      verticalGraphCutValue G (dysonMorseRay G₁ (I*d) p)-verticalGraphCutValue G (dysonMorseRay G₂ (I*e) q) ≠ 0 →
      Real.sqrt (p^2+(q-β)^2) ≤ 25*‖dysonMorseRay G₁ (I*d) p-dysonMorseRay G₂ (I*e) q‖ := by
  have hdRot : ‖I*d‖=1 := by rw [norm_mul,norm_I,hd,mul_one]
  have hdU : ‖I*d‖ ≤ (8/7:ℝ) := by rw [hdRot];norm_num
  have heRot : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hNearRot : ‖I*e-I*d‖ ≤ (1/7:ℝ) := by rw [←mul_sub,norm_mul,norm_I,one_mul];exact hNear
  let X := dysonMixedMorseRealProjection x t u₁ v₁ G₂ (I*d) (I*e)
  have hX (q : ℝ) (hq : q ∈ Icc (-ρ) ρ) : DifferentiableAt ℝ X q ∧ (1/4:ℝ) ≤ deriv X q ∧ deriv X q ≤ 2 :=
    dysonMixedMorseRealProjection_deriv_bounds x ht hv₁ hv₂ hMass₁ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hdRot hNearRot heRot hρ₁ hρ₂ hCenters (abs_le.mpr hq)
  obtain ⟨β,hβ,hShift⟩ := exists_shift_le_four_abs_of_deriv_quarter hρ.le X (fun q hq => (hX q hq).1)
    (fun q hq => (hX q hq).2.1)
  refine ⟨β,hβ,?_⟩
  intro p hp q hq hJump
  let z := dysonMorseRay G₁ (I*d) p
  let w := dysonMorseRay G₂ (I*e) q
  have hZ := dysonMorseRay_point_data x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁ (abs_le.mpr hp)
  have hSmallZ := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁ (abs_le.mpr hp)
  have hSmall : ‖z-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/800 := by
    change ‖z-stieltjesSpectralPoint u₁ v₁‖ ≤ (16/7:ℝ)*ρ at hSmallZ
    linarith only [hSmallZ,hρ₁,hv₁]
  have hZU : 0 < z.im := im_dysonMorseRay_pos x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁ (abs_le.mpr hp)
  have hWU : 0 < w.im := im_dysonMorseRay_pos x hv₂ G₂ hG₂ hSrc₂ hTarget₂ heRot hρ₂ (abs_le.mpr hq)
  have hW := dysonMorseRay_mem_nearby_saddle_source x ht hv₁ hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ heRot hρ₁ hρ₂ hCenters (abs_le.mpr hq)
  have hID : dysonSaddleHessian x u₁ v₁*(I*d)^2=(‖dysonSaddleHessian x u₁ v₁‖:ℂ) := by
    rw [mul_pow,I_sq,show dysonSaddleHessian x u₁ v₁*((-1)*d^2)= -(dysonSaddleHessian x u₁ v₁*d^2) by ring,hDir,neg_neg]
  have hPhase := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁ (abs_le.mpr hp)
  rw [hID] at hPhase
  have hPhaseReal : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)=
      ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ) := by
    simpa only [z, stieltjesSpectralPoint, Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat] using hPhase
  have hZI : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z).im=
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im := by
    have h := congrArg Complex.im hPhaseReal
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_eq_zero] using h
  have hZR : (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z).re := by
    have h := congrArg Complex.re hPhaseReal
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    have hNon : 0 ≤ ‖dysonSaddleHessian x u₁ v₁‖*p^2/2 := by positivity
    linarith only [h,hNon]
  have hProj := dyson_graph_cut_morse_norm_projection_bounds x ht hv₁ hMass₁ G hGraph hZU hWU hdRot hSmall hW hZI hZR hJump
  have hCoord : ‖dysonSaddleMorseCoordinate x t u₁ v₁ z‖=|p| := by
    rw [hZ.2.2,norm_mul,Complex.norm_real,Real.norm_eq_abs,hdRot,mul_one]
  have hParam : |p| ≤ 4*‖z-w‖ := by rw [←hCoord];exact hProj.1
  have hProjection : |X q| ≤ 6*‖z-w‖ := hProj.2
  exact single_cut_coordinates_sqrt_le_twentyfive (norm_nonneg _) hParam hProjection (hShift q hq)

end
end AggarwalHuang
