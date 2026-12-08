import AggarwalHuang.DysonTwoSaddleUniformRightNegativeKernel
import AggarwalHuang.DysonTwoSaddleGaussianFactor
import AggarwalHuang.DysonTwoSaddleContourCrossings

/-!
# The complete compact two-observation kernel contribution on the right arcs
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Interval ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000
attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand
attribute [local irreducible] dysonTwoSaddleGraphKernelRemainder

theorem smallSupport_twoSaddle_right_compact_uniform_kernel_bounds
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<1/16) (hv₂' : v₂<1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hNv : 1≤criticalCount m*(min v₁ v₂)^3)
    (Γ : DysonEnclosingContour a (u₂+v₂/2)) (has : a≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hConj : Γ.lower.path=fun q => conj (Γ.upper.path q)) :
    let N := criticalCount m
    let G := dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x
      (volume.restrict (Ioc (-1/8:ℝ) (1/8)))
    (IntegrableOn (fun q => Γ.lower.velocity q*G (Γ.lower.path q)) (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) ∧
      ‖∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), Γ.lower.velocity q*G (Γ.lower.path q)‖≤200*Real.pi*N*min v₁ v₂) ∧
    (IntegrableOn (fun q => Γ.upper.velocity q*G (Γ.upper.path q)) (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) ∧
      ‖∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), Γ.upper.velocity q*G (Γ.upper.path q)‖≤200*Real.pi*N*min v₁ v₂) := by
  intro N G
  let GP := dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x (volume.restrict (Ioc 0 (1/8:ℝ)))
  let GN := dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x (volume.restrict (Ioc (-1/8:ℝ) 0))
  let s := u₂-1/16+v₂/2
  let b := u₂+v₂/2
  have ht : 0<N⁻¹ := inv_pos.mpr (criticalCount_pos m)
  have hv18 : v₁≤(1/8:ℝ) := hv₁'.le.trans (by norm_num)
  have hv28 : v₂≤(1/8:ℝ) := hv₂'.le.trans (by norm_num)
  have hSplit (z : ℂ) (hz : ((dysonPairDescentGraph u₁ v₁).path z.im).re≠z.re) : G z=GN z+GP z :=
    smallSupport_twoSaddleGraphKernelRemainder_compact_split hx ht hu₁.1 hv18 z hz
  have hCross := smallSupport_twoSaddle_contour_crossings_ae_ne hx hu₁.1 hu₂.1 hv₁ hv₂ hv₁' hv₂'
    (hMass₁.trans hMass₂.symm) Γ hLeft hRight (fun q => congrFun hConj q)
  have hSub : Ioc s b⊆Ioc a b := Ioc_subset_Ioc has (le_refl b)
  have hArc (δ : DysonContourArc a b)
      (hOff : ∀ᵐ q ∂volume.restrict (Ioc s b),
        ((dysonPairDescentGraph u₁ v₁).path (δ.path q).im).re≠(δ.path q).re)
      {BP BN : ℝ}
      (hP : IntegrableOn (fun q => δ.velocity q*GP (δ.path q)) (Ioc s b) ∧
        ‖∫ q in Ioc s b, δ.velocity q*GP (δ.path q)‖≤BP)
      (hNeg : IntegrableOn (fun q => δ.velocity q*GN (δ.path q)) (Ioc s b) ∧
        ‖∫ q in Ioc s b, δ.velocity q*GN (δ.path q)‖≤BN) :
      IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc s b) ∧
        ‖∫ q in Ioc s b, δ.velocity q*G (δ.path q)‖≤BN+BP := by
    have hEq : (fun q => δ.velocity q*G (δ.path q)) =ᵐ[volume.restrict (Ioc s b)]
        (fun q => δ.velocity q*GN (δ.path q)+δ.velocity q*GP (δ.path q)) := by
      filter_upwards [hOff] with q hq
      rw [hSplit _ hq,mul_add]
    refine ⟨(hNeg.1.add hP.1).congr hEq.symm,?_⟩
    rw [integral_congr_ae hEq,integral_add hNeg.1 hP.1]
    exact (norm_add_le _ _).trans (add_le_add hNeg.2 hP.2)
  have hPU := smallSupport_twoSaddle_right_upper_positive_uniform_kernel_bound hx hu₁ hu₂ hv₁ hv₂ hv18 hv28
    hMass₁ hMass₂ hNv Γ has hRight
  have hPL := smallSupport_twoSaddle_right_lower_positive_uniform_kernel_bound hx hu₁ hu₂ hv₁ hv₂ hv₁'.le hv₂'.le
    hMass₁ hMass₂ hNv Γ has hRight hConj
  have hNU := smallSupport_twoSaddle_right_upper_negative_uniform_kernel_bound hx hu₁ hu₂ hv₁ hv₂ hv₁'.le hv₂'.le
    hMass₁ hMass₂ hNv Γ has hRight hConj
  have hNL := smallSupport_twoSaddle_right_lower_negative_uniform_kernel_bound hx hu₁ hu₂ hv₁ hv₂ hv₁'.le hv₂'.le
    hMass₁ hMass₂ hNv Γ has hRight hConj
  have hL := hArc Γ.lower (ae_restrict_of_ae_restrict_of_subset hSub hCross.1) hPL hNL
  have hU := hArc Γ.upper (ae_restrict_of_ae_restrict_of_subset hSub hCross.2) hPU hNU
  refine ⟨⟨hL.1,?_⟩,⟨hU.1,?_⟩⟩
  · refine hL.2.trans ?_
    dsimp only [N]
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (criticalCount_pos m).le) (le_min hv₁.le hv₂.le)]
  · refine hU.2.trans ?_
    dsimp only [N]
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (criticalCount_pos m).le) (le_min hv₁.le hv₂.le)]

end
end AggarwalHuang
