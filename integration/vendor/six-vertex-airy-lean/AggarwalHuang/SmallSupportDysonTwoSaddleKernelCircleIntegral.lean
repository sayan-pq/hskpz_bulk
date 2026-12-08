import AggarwalHuang.SmallSupportDysonTwoSaddleKernelTailIntegral

/-!
# Full descent integration over the circular completion
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

set_option maxHeartbeats 1000000

attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand

theorem norm_integral_smallSupport_twoSaddle_graphKernel_circle_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (z : ℂ) (hRe : z.re≤u₂-1/16+v₂/2)
    (hCircle : z.re^2+z.im^2=(u₂-1/16+v₂/2)^2+(1/8:ℝ)^2) :
    let N := criticalCount m
    let f (a : ℝ) := (N:ℂ)*dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z
    Integrable f ∧ ‖dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x volume z‖≤83722240 := by
  intro N f
  have hNP : 0<N := criticalCount_pos m
  have hGeo : dysonPairAscentPoint u₂ v₂ z := Or.inl ⟨hRe,hCircle⟩
  have hPos := norm_integral_smallSupport_twoSaddle_graphKernel_positive_tail_le hx hu₁ hu₂
    hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ z hGeo
  have hNeg := norm_integral_smallSupport_twoSaddle_graphKernel_negative_tail_le hx hu₁ hu₂
    hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ z hGeo
  dsimp only at hPos hNeg
  have hRawM : Measurable (fun a : ℝ => dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z) :=
    (measurable_dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x).comp
      (show Measurable (fun a : ℝ => (z,a)) from measurable_const.prodMk measurable_id)
  have hfM : Measurable f := hRawM.const_mul (N:ℂ)
  have hMid (a : ℝ) (ha : a∈Ioc (-1/8:ℝ) (1/8)) : ‖f a‖≤3932160 := by
    have ha' : |a|≤(1/8:ℝ) := abs_le.mpr ⟨by linarith only [ha.1],ha.2⟩
    rw [show ‖f a‖=N*‖dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z‖ from by
      rw [show f a=(N:ℂ)*dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z from rfl,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hNP] ]
    exact norm_smallSupport_twoSaddle_graphKernel_circle_scaled_le hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
      hMass₁ hMass₂ ha' z hRe hCircle
  have hMidI : IntegrableOn f (Ioc (-1/8:ℝ) (1/8)) := by
    apply (integrableOn_const (μ:=volume) (s:=Ioc (-1/8:ℝ) (1/8)) (C:=(3932160:ℝ)) (by simp)).mono'
      hfM.aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioc).mono hMid
  have hMidNorm : ‖∫ a in Ioc (-1/8:ℝ) (1/8), f a‖≤983040 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1/8:ℝ)) (b:=(1/8:ℝ))
      (C:=(3932160:ℝ)) (fun a ha => hMid a (by rwa [uIoc_of_le (by norm_num : (-1/8:ℝ)≤1/8)] at ha))
    rw [intervalIntegral.integral_of_le (by norm_num : (-1/8:ℝ)≤1/8)] at h
    norm_num at h
    simpa only [neg_div] using h
  have hLeftI : IntegrableOn f (Iic (1/8:ℝ)) := by
    have h := integrableOn_union.mpr ⟨hNeg.1,hMidI⟩
    rwa [Iic_union_Ioc_eq_Iic (by norm_num : (-1/8:ℝ)≤1/8)] at h
  have hI : Integrable f := by
    have h := integrableOn_union.mpr ⟨hLeftI,hPos.1⟩
    rw [Iic_union_Ioi] at h
    exact integrableOn_univ.mp h
  have hDisjoint : Disjoint (Iic (-1/8:ℝ)) (Ioc (-1/8:ℝ) (1/8)) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (show (-1/8:ℝ)<a from hb.1).not_ge (show a≤(-1/8:ℝ) from ha)
  have hSplitMid := setIntegral_union hDisjoint measurableSet_Ioc hNeg.1 hMidI
  rw [Iic_union_Ioc_eq_Iic (by norm_num : (-1/8:ℝ)≤1/8)] at hSplitMid
  have hSplit : (∫ a : ℝ, f a)=
      ((∫ a in Iic (-1/8:ℝ), f a)+(∫ a in Ioc (-1/8:ℝ) (1/8), f a))+
        (∫ a in Ioi (1/8:ℝ), f a) := by
    have h := integral_add_compl (s:=Iic (1/8:ℝ)) measurableSet_Iic hI
    rw [compl_Iic,hSplitMid] at h
    exact h.symm
  have hNorm : ‖∫ a : ℝ, f a‖≤83722240 := by
    rw [hSplit]
    refine ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    linarith only [hNeg.2,hMidNorm,hPos.2]
  have hPull : dysonTwoSaddleGraphKernelRemainder N⁻¹ u₁ v₁ u₂ v₂ x volume z=∫ a : ℝ, f a := by
    unfold dysonTwoSaddleGraphKernelRemainder
    rw [← Complex.ofReal_inv,inv_inv,← integral_const_mul]
  exact ⟨hI,by rw [hPull]; exact hNorm⟩

end
end AggarwalHuang
