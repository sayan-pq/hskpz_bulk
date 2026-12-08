import AggarwalHuang.DysonTwoSaddleGraphKernelMeasure
import AggarwalHuang.GaussianTailRemainderBound

/-!
# Integrated outer tails of the two-observation kernel
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand

theorem norm_integral_smallSupport_twoSaddle_graphKernel_positive_tail_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (z : ℂ) (hz : dysonPairAscentPoint u₂ v₂ z) :
    let N := criticalCount m
    let f (a : ℝ) := (N:ℂ)*dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z
    IntegrableOn f (Ioi (1/8:ℝ)) ∧ ‖∫ a in Ioi (1/8:ℝ), f a‖≤41369600 := by
  intro N f
  have hN : 1≤N := by unfold N criticalCount; exact_mod_cast Nat.le_add_left 1 m
  have hNP : 0<N := zero_lt_one.trans_le hN
  have hRawM : Measurable (fun a : ℝ => dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z) :=
    (measurable_dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x).comp
      (show Measurable (fun a : ℝ => (z,a)) from measurable_const.prodMk measurable_id)
  have hfM : Measurable f := hRawM.const_mul (N:ℂ)
  have hBound (a : ℝ) (ha : a∈Ioi (1/8:ℝ)) :
      ‖f a‖≤64*(N*(a+7)*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2))) := by
    have ha' : 0≤a := (by norm_num : (0:ℝ)≤1/8).trans ha.le
    have hAbs : (1/8:ℝ)≤|a| := by rw [abs_of_nonneg ha']; exact ha.le
    have h := norm_smallSupport_twoSaddle_graphKernel_tail_scaled_le hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
      hMass₁ hMass₂ hAbs z hz
    dsimp only at h
    change N*‖dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z‖≤_ at h
    rw [show ‖f a‖=N*‖dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z‖ from by
      rw [show f a=(N:ℂ)*dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z from rfl,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hNP]]
    simpa only [abs_of_nonneg ha'] using h
  obtain ⟨hI,hB⟩ := norm_integral_le_of_gaussian_descent_tail hN (by norm_num : (0:ℝ)≤64)
    f hfM.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono hBound)
  exact ⟨hI,hB.trans_eq (by norm_num)⟩

theorem norm_integral_smallSupport_twoSaddle_graphKernel_negative_tail_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (z : ℂ) (hz : dysonPairAscentPoint u₂ v₂ z) :
    let N := criticalCount m
    let f (a : ℝ) := (N:ℂ)*dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z
    IntegrableOn f (Iic (-1/8:ℝ)) ∧ ‖∫ a in Iic (-1/8:ℝ), f a‖≤41369600 := by
  intro N f
  have hN : 1≤N := by unfold N criticalCount; exact_mod_cast Nat.le_add_left 1 m
  have hNP : 0<N := zero_lt_one.trans_le hN
  have hRawM : Measurable (fun a : ℝ => dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z) :=
    (measurable_dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x).comp
      (show Measurable (fun a : ℝ => (z,a)) from measurable_const.prodMk measurable_id)
  have hfM : Measurable f := hRawM.const_mul (N:ℂ)
  have hBound (a : ℝ) (ha : a∈Ioi (1/8:ℝ)) :
      ‖f (-a)‖≤64*(N*(a+7)*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2))) := by
    have ha' : 0≤a := (by norm_num : (0:ℝ)≤1/8).trans ha.le
    have hAbs : (1/8:ℝ)≤|-a| := by rw [abs_neg,abs_of_nonneg ha']; exact ha.le
    have h := norm_smallSupport_twoSaddle_graphKernel_tail_scaled_le hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
      hMass₁ hMass₂ hAbs z hz
    dsimp only at h
    change N*‖dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (-a) z‖≤_ at h
    rw [show ‖f (-a)‖=N*‖dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (-a) z‖ from by
      rw [show f (-a)=(N:ℂ)*dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x (-a) z from rfl,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hNP]]
    simpa only [abs_neg,abs_of_nonneg ha',neg_sq] using h
  obtain ⟨hI,hB⟩ := norm_integral_le_of_gaussian_descent_tail hN (by norm_num : (0:ℝ)≤64)
    (fun a => f (-a)) (hfM.comp measurable_neg |>.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono hBound)
  have hIio : IntegrableOn f (Iio (-(1/8):ℝ)) := by
    have hI' : IntegrableOn (fun a : ℝ => f (-a)) (Ioi (-(-(1/8:ℝ)))) := by rw [neg_neg]; exact hI
    have hJ : IntegrableOn (fun a : ℝ => f (-(-a))) (Iio (-(1/8):ℝ)) := hI'.comp_neg_Iio (c:=-(1/8:ℝ))
    convert hJ using 1
    funext a
    rw [neg_neg]
  have hIic : IntegrableOn f (Iic (-1/8:ℝ)) := by
    simpa only [neg_div] using (Iff.mpr integrableOn_Iic_iff_integrableOn_Iio hIio)
  rw [integral_comp_neg_Ioi (1/8:ℝ) f] at hB
  refine ⟨hIic,?_⟩
  have hB' : ‖∫ a in Iic (-(1/8):ℝ), f a‖≤41369600 := hB.trans_eq (by norm_num)
  simpa only [neg_div] using hB' 

end
end AggarwalHuang
