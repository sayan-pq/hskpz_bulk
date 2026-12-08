import AggarwalHuang.DysonTwoSaddleUnequalRightPositiveKernel
import AggarwalHuang.DysonTwoSaddleKernelConjugation

/-!
# The actual negative-descent local kernel sectors
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000
attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand
attribute [local irreducible] dysonTwoSaddleGraphKernelRemainder
attribute [local irreducible] dysonTwoSaddleKernelConjugationFactor

theorem smallSupport_twoSaddle_right_upper_negative_unequal_kernel_bound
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
    let μ := (volume : Measure ℝ).restrict (Ioc (-1/8:ℝ) 0)
    let G := dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x μ
    let g (q : ℝ) := Γ.upper.velocity q*G (Γ.upper.path q)
    IntegrableOn g (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) ∧
      ‖∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), g q‖≤900*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro N y₁ y₂ μ G g
  let GP := dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x (volume.restrict (Ioc 0 (1/8:ℝ)))
  let F (q : ℝ) := Γ.lower.velocity q*GP (Γ.lower.path q)
  let C := dysonTwoSaddleKernelConjugationFactor N⁻¹ u₁ v₁ u₂ v₂ x
  obtain ⟨hI,hB⟩ := smallSupport_twoSaddle_right_lower_positive_unequal_kernel_bound hx hu₁ hu₂
    hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hY Γ has hRight hConj
  dsimp only at hI hB
  have hIF : IntegrableOn F (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) := by
    simpa only [F,GP,N] using hI
  have hBF : ‖∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), F q‖≤900*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
    simpa only [F,GP,N,y₁,y₂] using hB
  have hEq (q : ℝ) (hq : q∈Ioo (u₂-1/16+v₂/2) (u₂+v₂/2)) : g q= -C*conj (F q) := by
    have hRe : (1/2:ℝ)≤(Γ.upper.path q).re := by
      rw [hRight q ⟨hq.1.le,hq.2.le⟩]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
      linarith only [hq.1,hu₂.1,hv₂]
    dsimp only [g,G,μ,F,GP]
    rw [smallSupport_twoSaddle_graphKernel_negative_local_eq_conj hx hu₁.1
      (hv₁'.trans (by norm_num : (1/16:ℝ)≤1/8)) _ hRe,congrFun hConj q,
      Γ.upper_velocity_eq_of_tilted_segment has hRight hq,
      Γ.lower_velocity_eq_of_tilted_segment has hRight hConj hq]
    dsimp only [C]
    simp only [map_mul,map_add,map_one,Complex.conj_ofNat,Complex.conj_I]
    ring
  have hAE := ae_eq_restrict_Ioc_of_eqOn_Ioo hEq
  have hCI := (Complex.conjCLE.toContinuousLinearMap.integrable_comp hIF).const_mul (-C)
  refine ⟨hCI.congr hAE.symm,?_⟩
  rw [integral_congr_ae hAE,integral_const_mul,integral_conj,norm_mul,norm_neg,
    show ‖C‖=1 from norm_dysonTwoSaddleKernelConjugationFactor _ _ _ _ _ _,Complex.norm_conj,one_mul]
  exact hBF

theorem smallSupport_twoSaddle_right_lower_negative_unequal_kernel_bound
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
    let μ := (volume : Measure ℝ).restrict (Ioc (-1/8:ℝ) 0)
    let G := dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x μ
    let g (q : ℝ) := Γ.lower.velocity q*G (Γ.lower.path q)
    IntegrableOn g (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) ∧
      ‖∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), g q‖≤4200*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro N y₁ y₂ μ G g
  let GP := dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x (volume.restrict (Ioc 0 (1/8:ℝ)))
  let F (q : ℝ) := Γ.upper.velocity q*GP (Γ.upper.path q)
  let C := dysonTwoSaddleKernelConjugationFactor N⁻¹ u₁ v₁ u₂ v₂ x
  obtain ⟨hI,hB⟩ := smallSupport_twoSaddle_right_upper_positive_unequal_kernel_bound hx hu₁ hu₂
    hv₁ hv₂ (hv₁'.trans (by norm_num : (1/16:ℝ)≤1/8)) (hv₂'.trans (by norm_num : (1/16:ℝ)≤1/8))
    hMass₁ hMass₂ hY Γ has hRight
  dsimp only at hI hB
  have hIF : IntegrableOn F (Ioc (u₂-1/16+v₂/2) (u₂+v₂/2)) := by
    simpa only [F,GP,N] using hI
  have hBF : ‖∫ q in Ioc (u₂-1/16+v₂/2) (u₂+v₂/2), F q‖≤4200*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
    simpa only [F,GP,N,y₁,y₂] using hB
  have hEq (q : ℝ) (hq : q∈Ioo (u₂-1/16+v₂/2) (u₂+v₂/2)) : g q= -C*conj (F q) := by
    have hRe : (1/2:ℝ)≤(Γ.lower.path q).re := by
      rw [congrFun hConj q,Complex.conj_re,hRight q ⟨hq.1.le,hq.2.le⟩]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
      linarith only [hq.1,hu₂.1,hv₂]
    dsimp only [g,G,μ,F,GP]
    rw [smallSupport_twoSaddle_graphKernel_negative_local_eq_conj hx hu₁.1
      (hv₁'.trans (by norm_num : (1/16:ℝ)≤1/8)) _ hRe,congrFun hConj q,
      Γ.upper_velocity_eq_of_tilted_segment has hRight hq,
      Γ.lower_velocity_eq_of_tilted_segment has hRight hConj hq]
    dsimp only [C]
    simp only [map_mul,map_sub,map_one,Complex.conj_ofNat,Complex.conj_I,Complex.conj_conj]
    ring
  have hAE := ae_eq_restrict_Ioc_of_eqOn_Ioo hEq
  have hCI := (Complex.conjCLE.toContinuousLinearMap.integrable_comp hIF).const_mul (-C)
  refine ⟨hCI.congr hAE.symm,?_⟩
  rw [integral_congr_ae hAE,integral_const_mul,integral_conj,norm_mul,norm_neg,
    show ‖C‖=1 from norm_dysonTwoSaddleKernelConjugationFactor _ _ _ _ _ _,Complex.norm_conj,one_mul]
  exact hBF

end
end AggarwalHuang
