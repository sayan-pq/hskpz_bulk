import AggarwalHuang.SmallSupportDysonTwoSaddleKernelCircleIntegral
import AggarwalHuang.DysonArcPieceBound

/-!
# The nonlocal arc contributions of the two-observation graph kernel
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

private theorem ascentPoint_circle_of_re_le {u v : ℝ} {z : ℂ}
    (hz : dysonPairAscentPoint u v z) (hRe : z.re≤u-1/16+v/2) :
    z.re^2+z.im^2=(u-1/16+v/2)^2+(1/8:ℝ)^2 := by
  rcases hz with hz | hz
  · exact hz.2
  · have he : z.re=u-1/16+v/2 := le_antisymm hRe hz.1.1
    have hIm : |z.im|=(1/8:ℝ) := by rw [hz.2,he]; ring
    have hSq : z.im^2=(1/8:ℝ)^2 := by rw [← sq_abs,hIm]
    rw [he,hSq]

theorem norm_integral_smallSupport_twoSaddle_circle_arc_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a u₁ v₁ u₂ v₂ : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (δ : DysonContourArc a (u₂+v₂/2)) (haS : a≤u₂-1/16+v₂/2)
    (hWidth : u₂-1/16+v₂/2-a≤4)
    (hGeom : ∀ q∈Ioc a (u₂-1/16+v₂/2), dysonPairAscentPoint u₂ v₂ (δ.path q))
    (hLeft : ∀ q∈Ioc a (u₂-1/16+v₂/2), (δ.path q).re≤u₂-1/16+v₂/2)
    (hVel : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a (u₂-1/16+v₂/2))), ‖δ.velocity q‖≤4) :
    let G := dysonTwoSaddleGraphKernelRemainder (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x volume
    IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc a (u₂-1/16+v₂/2)) ∧
      ‖∫ q in Ioc a (u₂-1/16+v₂/2), δ.velocity q*G (δ.path q)‖≤1339555840 := by
  intro G
  have hGM : Measurable G := measurable_dysonTwoSaddleGraphKernelRemainder _ _ _ _ _ _ _
  have hBound (q : ℝ) (hq : q∈Ioc a (u₂-1/16+v₂/2)) : ‖G (δ.path q)‖≤83722240 :=
    (norm_integral_smallSupport_twoSaddle_graphKernel_circle_le hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
      hMass₁ hMass₂ (δ.path q) (hLeft q hq) (ascentPoint_circle_of_re_le (hGeom q hq) (hLeft q hq))).2
  obtain ⟨hI,hB⟩ := δ.integrableOn_piece_and_norm_integral_le (le_refl a) haS
    (by linarith : u₂-1/16+v₂/2≤u₂+v₂/2)
    (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤83722240) hGM hVel hBound
  exact ⟨hI,hB.trans (by nlinarith only [hWidth])⟩

theorem norm_integral_smallSupport_twoSaddle_tail_arc_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a u₁ v₁ u₂ v₂ : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (δ : DysonContourArc a (u₂+v₂/2)) (haS : a≤u₂-1/16+v₂/2)
    (hGeom : ∀ q∈Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), dysonPairAscentPoint u₂ v₂ (δ.path q))
    (hVel : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2))), ‖δ.velocity q‖≤4)
    (μ : Measure ℝ) [SFinite μ]
    (hμ : μ=volume.restrict (Ioi (1/8:ℝ)) ∨ μ=volume.restrict (Iic (-1/8:ℝ))) :
    let G := dysonTwoSaddleGraphKernelRemainder (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x μ
    IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) ∧
      ‖∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), δ.velocity q*G (δ.path q)‖≤10342400 := by
  intro G
  have hGM : Measurable G := measurable_dysonTwoSaddleGraphKernelRemainder _ _ _ _ _ _ _
  have hPull (z : ℂ) : G z=∫ a : ℝ, (criticalCount m:ℂ)*
      dysonTwoSaddleGraphKernelIntegrand (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x a z ∂μ := by
    unfold G dysonTwoSaddleGraphKernelRemainder
    rw [← Complex.ofReal_inv,inv_inv,← integral_const_mul]
  have hBound (q : ℝ) (hq : q∈Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) : ‖G (δ.path q)‖≤41369600 := by
    rw [hPull]
    rcases hμ with he | he
    · rw [he]
      exact (norm_integral_smallSupport_twoSaddle_graphKernel_positive_tail_le hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
        hMass₁ hMass₂ (δ.path q) (hGeom q hq)).2
    · rw [he]
      exact (norm_integral_smallSupport_twoSaddle_graphKernel_negative_tail_le hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
        hMass₁ hMass₂ (δ.path q) (hGeom q hq)).2
  obtain ⟨hI,hB⟩ := δ.integrableOn_piece_and_norm_integral_le haS
    (by linarith : u₂-1/16+v₂/2≤u₂+v₂/2) (le_refl (u₂+v₂/2))
    (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤41369600) hGM hVel hBound
  exact ⟨hI,hB.trans_eq (by ring)⟩

end
end AggarwalHuang
