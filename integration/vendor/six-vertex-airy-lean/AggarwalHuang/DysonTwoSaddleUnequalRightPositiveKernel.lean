import AggarwalHuang.DysonTwoSaddleUnequalAffineKernel
import AggarwalHuang.DysonTwoSaddleLocalAffineIntegrability
import AggarwalHuang.DysonTwoSaddleGraphKernelMeasure

/-!
# Actual positive-descent local kernel integrals on the enclosing contour
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand

private theorem positive_unequal_kernel_factor (N : ℝ) (V W : ℂ) (f K : ℝ → ℂ)
    (hK : ∀ A∈Ioo (0:ℝ) (1/8), f A=W*K A) :
    V*((N:ℂ)*∫ A in (0:ℝ)..(1/8:ℝ), f A)=
      (N:ℂ)*(V*W)*∫ A in (0:ℝ)..(1/8:ℝ), K A := by
  have hInt : (∫ A in (0:ℝ)..(1/8:ℝ), f A)=W*∫ A in (0:ℝ)..(1/8:ℝ), K A := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral_eq_of_eqOn_Ioo (by norm_num) hK
  rw [hInt]
  ring

theorem smallSupport_twoSaddle_right_upper_positive_unequal_kernel_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/8) (hv₂' : v₂≤1/8)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂)
    (Γ : DysonEnclosingContour a (u₂+v₂/2)) (has : a≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I) :
    let N := criticalCount m
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    let μ := (volume : Measure ℝ).restrict (Ioc 0 (1/8:ℝ))
    let G := dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x μ
    let g (q : ℝ) := Γ.upper.velocity q*G (Γ.upper.path q)
    IntegrableOn g (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) ∧
      ‖∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), g q‖≤4200*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro N y₁ y₂ μ G g
  have hN : 0<N := criticalCount_pos m
  obtain ⟨hI,_hU,_hS⟩ := norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  have hEq (q : ℝ) (hq : q∈Ioo (u₂-1/16+v₂/2) (u₂+v₂/2)) :
      g q=(N:ℂ)*(((1:ℂ)-2*I)*((1/2:ℂ)+I))*
        ∫ A in (0:ℝ)..(1/8:ℝ),
          dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (A-v₁,2*(u₂-q)) := by
    dsimp only [g,G,dysonTwoSaddleGraphKernelRemainder]
    rw [← Complex.ofReal_inv,inv_inv,Γ.upper_velocity_eq_of_tilted_segment has hRight hq]
    change ((1:ℂ)-2*I)*((N:ℂ)*(∫ A in Ioc (0:ℝ) (1/8:ℝ),
      dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x A (Γ.upper.path q)))=_
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/8)]
    apply positive_unequal_kernel_factor
    intro A hA
    have hZ : Γ.upper.path q=dysonPairSaddleRay (-1) u₂ v₂ (2*(u₂-q)) := by
      rw [hRight q ⟨hq.1.le,hq.2.le⟩]
      unfold dysonPairSaddleRay
      push_cast
      ring
    unfold dysonTwoSaddleGraphKernelIntegrand
    dsimp only
    rw [dysonPairDescentGraph_velocity_positive hA,
      dysonPairDescentGraph_path_positive ⟨hA.1.le,hA.2.le⟩,hZ]
    unfold dysonPairTwoSaddleLocalKernelIntegrand
    dsimp only
    ring
  obtain ⟨hGI,hInt⟩ := twoSaddle_right_positive_transfer
    (dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x)
    ((N:ℂ)*(((1:ℂ)-2*I)*((1/2:ℂ)+I))) g hI hEq
  refine ⟨hGI,?_⟩
  have hPull : (∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), g q)=
      (N:ℂ)*(∫ q in (u₂-1/16+v₂/2)..(u₂+v₂/2), ∫ A in (0:ℝ)..(1/8:ℝ),
        (((1:ℂ)-2*I)*((1/2:ℂ)+I))*
          dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (A-v₁,2*(u₂-q))) := by
    rw [hInt]
    simp_rw [intervalIntegral.integral_const_mul]
    ring
  rw [hPull,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
  exact norm_integral_smallSupport_twoSaddleLocal_weighted_affine_unequal_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hY


theorem smallSupport_twoSaddle_right_lower_positive_unequal_kernel_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂)
    (Γ : DysonEnclosingContour a (u₂+v₂/2)) (has : a≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : Γ.lower.path=fun q => conj (Γ.upper.path q)) :
    let N := criticalCount m
    let y₁ := dysonGraphEdge N⁻¹ x u₁ v₁
    let y₂ := dysonGraphEdge N⁻¹ x u₂ v₂
    let μ := (volume : Measure ℝ).restrict (Ioc 0 (1/8:ℝ))
    let G := dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x μ
    let g (q : ℝ) := Γ.lower.velocity q*G (Γ.lower.path q)
    IntegrableOn g (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) ∧
      ‖∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), g q‖≤900*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro N y₁ y₂ μ G g
  have hN : 0<N := criticalCount_pos m
  obtain ⟨hI,_hU⟩ := norm_integral_smallSupport_dysonPairTwoSaddleCrossKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  have hEq (q : ℝ) (hq : q∈Ioo (u₂-1/16+v₂/2) (u₂+v₂/2)) :
      g q=(N:ℂ)*(((1:ℂ)+2*I)*((1/2:ℂ)+I))*
        ∫ A in (0:ℝ)..(1/8:ℝ),
          dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (A-v₁,2*(u₂-q)) := by
    dsimp only [g,G,dysonTwoSaddleGraphKernelRemainder]
    rw [← Complex.ofReal_inv,inv_inv,Γ.lower_velocity_eq_of_tilted_segment has hRight hConj hq]
    change ((1:ℂ)+2*I)*((N:ℂ)*(∫ A in Ioc (0:ℝ) (1/8:ℝ),
      dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x A (Γ.lower.path q)))=_
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/8)]
    apply positive_unequal_kernel_factor
    intro A hA
    have hZ : Γ.lower.path q=conj (dysonPairSaddleRay (-1) u₂ v₂ (2*(u₂-q))) := by
      rw [congrFun hConj q,hRight q ⟨hq.1.le,hq.2.le⟩]
      unfold dysonPairSaddleRay
      simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
      push_cast
      ring
    unfold dysonTwoSaddleGraphKernelIntegrand
    dsimp only
    rw [dysonPairDescentGraph_velocity_positive hA,
      dysonPairDescentGraph_path_positive ⟨hA.1.le,hA.2.le⟩,hZ]
    unfold dysonPairTwoSaddleCrossKernelIntegrand
    dsimp only
    ring
  obtain ⟨hGI,hInt⟩ := twoSaddle_right_positive_transfer
    (dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x)
    ((N:ℂ)*(((1:ℂ)+2*I)*((1/2:ℂ)+I))) g hI hEq
  refine ⟨hGI,?_⟩
  have hPull : (∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), g q)=
      (N:ℂ)*(∫ q in (u₂-1/16+v₂/2)..(u₂+v₂/2), ∫ A in (0:ℝ)..(1/8:ℝ),
        (((1:ℂ)+2*I)*((1/2:ℂ)+I))*
          dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (A-v₁,2*(u₂-q))) := by
    rw [hInt]
    simp_rw [intervalIntegral.integral_const_mul]
    ring
  rw [hPull,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
  exact norm_integral_smallSupport_twoSaddleCross_weighted_affine_unequal_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hY

end
end AggarwalHuang
