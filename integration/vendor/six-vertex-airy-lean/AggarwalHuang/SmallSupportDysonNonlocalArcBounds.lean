import AggarwalHuang.SmallSupportDysonCircularCountBound
import AggarwalHuang.GaussianGraphRemainderMeasurable
import AggarwalHuang.DysonArcPieceBound

/-!
# Uniform nonlocal pieces of the full count-contour remainder
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

private theorem ascentPoint_circle_eq_of_re_le {u v : ℝ} {z : ℂ}
    (hz : dysonPairAscentPoint u v z) (hRe : z.re≤u-1/16+v/2) :
    z.re^2+z.im^2=(u-1/16+v/2)^2+(1/8:ℝ)^2 := by
  rcases hz with hz | hz
  · exact hz.2
  · have he : z.re=u-1/16+v/2 := le_antisymm hRe hz.1.1
    have hIm : |z.im|=(1/8:ℝ) := by rw [hz.2,he]; ring
    have hSq : z.im^2=(1/8:ℝ)^2 := by rw [← sq_abs,hIm]
    rw [he,hSq]

/-- The full descent integral over a circular outer arc has a uniform
bound after including the enclosing-contour velocity. -/
theorem norm_integral_smallSupport_circle_arc_piece_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v r : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m)
    (δ : DysonContourArc (-r) (u+v/2)) (haS : -r≤u-1/16+v/2)
    (hWidth : u-1/16+v/2+r≤4)
    (hGeom : ∀ q∈Ioc (-r) (u-1/16+v/2), dysonPairAscentPoint u v (δ.path q))
    (hLeft : ∀ q∈Ioc (-r) (u-1/16+v/2), (δ.path q).re≤u-1/16+v/2)
    (hVel : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) (u-1/16+v/2))), ‖δ.velocity q‖≤4) :
    let P := dysonStartingPolynomial x
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    let G := gaussianGraphSimplePoleRemainder (dysonPairDescentGraph u v) P t y
    IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc (-r) (u-1/16+v/2)) ∧
      ‖∫ q in Ioc (-r) (u-1/16+v/2), δ.velocity q*G (δ.path q)‖≤1449656320 := by
  intro P t y G
  have hVelM : Measurable (dysonPairDescentGraph u v).velocity :=
    (Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I
  have hGM : Measurable G := measurable_gaussianGraphSimplePoleRemainder _ hVelM P t y
  have hBound (q : ℝ) (hq : q∈Ioc (-r) (u-1/16+v/2)) : ‖G (δ.path q)‖≤90603520 := by
    have h := norm_integral_smallSupport_graph_over_circle_le hx hu hv hv' hM (δ.path q)
      (hLeft q hq) (ascentPoint_circle_eq_of_re_le (hGeom q hq) (hLeft q hq))
    exact h.2
  have hsb : u-1/16+v/2≤u+v/2 := by linarith
  obtain ⟨hI,hNorm⟩ := δ.integrableOn_piece_and_norm_integral_le
    (le_refl (-r)) haS hsb (by norm_num : (0:ℝ)≤4)
    (by norm_num : (0:ℝ)≤90603520) hGM hVel hBound
  refine ⟨hI,hNorm.trans ?_⟩
  nlinarith only [hWidth]

/-- Either outer descent tail has a uniform bound over a straight
right-hand enclosing-contour piece. -/
theorem norm_integral_smallSupport_tail_arc_piece_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {a u v : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m)
    (δ : DysonContourArc a (u+v/2)) (haS : a≤u-1/16+v/2)
    (hGeom : ∀ q∈Ioc (u-1/16+v/2) (u+v/2), dysonPairAscentPoint u v (δ.path q))
    (hVel : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (u-1/16+v/2) (u+v/2))), ‖δ.velocity q‖≤4)
    (μ : Measure ℝ) [SFinite μ]
    (hμ : μ=volume.restrict (Ioi (1/8:ℝ)) ∨ μ=volume.restrict (Iic (-1/8:ℝ))) :
    let P := dysonStartingPolynomial x
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand P t y
    let γ := dysonPairDescentGraph u v
    let G (z : ℂ) := (F z)⁻¹*∫ a : ℝ, γ.velocity a*(deriv F (γ.path a)/(γ.path a-z)) ∂μ
    IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc (u-1/16+v/2) (u+v/2)) ∧
      ‖∫ q in Ioc (u-1/16+v/2) (u+v/2), δ.velocity q*G (δ.path q)‖≤10342400 := by
  intro P t y F γ G
  have hVelM : Measurable γ.velocity :=
    (Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I
  have hGM : Measurable G := measurable_gaussianGraphSimplePoleRemainder_measure γ hVelM P t y μ
  have hPull (z : ℂ) :
      G z=∫ a : ℝ, γ.velocity a*((F z)⁻¹*deriv F (γ.path a)/(γ.path a-z)) ∂μ := by
    unfold G
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by ring
  have hBound (q : ℝ) (hq : q∈Ioc (u-1/16+v/2) (u+v/2)) : ‖G (δ.path q)‖≤41369600 := by
    rw [hPull]
    rcases hμ with hμ | hμ
    · rw [hμ]
      exact (norm_integral_smallSupport_graph_positive_tail_of_ascentPoint_le hx hu hv hv' hM
        (δ.path q) (hGeom q hq)).2
    · rw [hμ]
      exact (norm_integral_smallSupport_graph_negative_tail_of_ascentPoint_le hx hu hv hv' hM
        (δ.path q) (hGeom q hq)).2
  obtain ⟨hI,hNorm⟩ := δ.integrableOn_piece_and_norm_integral_le haS
    (by linarith : u-1/16+v/2≤u+v/2) (le_refl (u+v/2))
    (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤41369600) hGM hVel hBound
  refine ⟨hI,hNorm.trans_eq ?_⟩
  ring

end
end AggarwalHuang
