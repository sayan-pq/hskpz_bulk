import AggarwalHuang.DysonTwoSaddleLocalAffineIntegral

/-!
# Uniform local two-saddle kernel estimates above the microscopic scale
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

theorem three_pi_div_sqrt_saddle_le {N v : ℝ} (hN : 0<N) (hv : 0<v)
    (hNv : 1≤N*v^3) : N*(3*Real.pi/Real.sqrt (N*v/80))≤27*Real.pi*N*v := by
  have hA : 0<Real.sqrt (N*v/80) := Real.sqrt_pos.mpr (by positivity)
  have hS : 1/(9*v)≤Real.sqrt (N*v/80) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,one_pow]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(9*v)^2)).2
    nlinarith only [hNv]
  have hOne : 1≤Real.sqrt (N*v/80)*(9*v) := (div_le_iff₀ (by positivity : (0:ℝ)<9*v)).mp hS
  calc
    _ = (3*Real.pi*N)/Real.sqrt (N*v/80) := by ring
    _ ≤ 27*Real.pi*N*v := (div_le_iff₀ hA).2 (by
      have h := mul_le_mul_of_nonneg_left hOne (show 0≤3*Real.pi*N by positivity)
      nlinarith only [h])

theorem norm_integral_smallSupport_twoSaddleLocal_scaled_uniform_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/8) (hv₂' : v₂≤1/8)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hNv : 1≤criticalCount m*(min v₁ v₂)^3) :
    let N := criticalCount m
    let J := Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)
    N*‖∫ p : ℝ×ℝ, J.indicator (dysonPairTwoSaddleLocalKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x) p
      ∂((volume : Measure ℝ).prod volume)‖≤27*Real.pi*N*min v₁ v₂ := by
  intro N J
  obtain ⟨_hI,hU,_hS⟩ := norm_integral_smallSupport_dysonPairTwoSaddleLocalKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  exact (mul_le_mul_of_nonneg_left hU (criticalCount_pos m).le).trans
    (three_pi_div_sqrt_saddle_le (criticalCount_pos m) (lt_min hv₁ hv₂) hNv)

theorem norm_integral_smallSupport_twoSaddleCross_scaled_uniform_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hNv : 1≤criticalCount m*(min v₁ v₂)^3) :
    let N := criticalCount m
    let J := Icc (-v₁) (1/8-v₁) ×ˢ Icc (-v₂) (1/8-v₂)
    N*‖∫ p : ℝ×ℝ, J.indicator (dysonPairTwoSaddleCrossKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x) p
      ∂((volume : Measure ℝ).prod volume)‖≤120*Real.pi*N*min v₁ v₂ := by
  intro N J
  let V := min v₁ v₂
  have hN : 0<N := criticalCount_pos m
  have hV : 0<V := lt_min hv₁ hv₂
  have hS : 2*V≤v₁+v₂ := by dsimp only [V]; linarith only [min_le_left v₁ v₂,min_le_right v₁ v₂]
  obtain ⟨_hI,hU⟩ := norm_integral_smallSupport_dysonPairTwoSaddleCrossKernel_le
    hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂
  calc
    _ ≤ N*(240*Real.pi/(N*V*(v₁+v₂))) := mul_le_mul_of_nonneg_left hU hN.le
    _ ≤ 120*Real.pi*N*V := by
      rw [show N*(240*Real.pi/(N*V*(v₁+v₂)))=240*Real.pi/(V*(v₁+v₂)) by field_simp [hN.ne'] ]
      apply (div_le_iff₀ (mul_pos hV (by positivity : 0<v₁+v₂))).2
      have hMass : 1≤N*V^3 := hNv
      have hScale := mul_le_mul_of_nonneg_left hS (show 0≤N*V^2 by positivity)
      have hP := mul_le_mul_of_nonneg_left hMass (show 0≤240*Real.pi by positivity)
      have hQ := mul_le_mul_of_nonneg_left hScale (show 0≤120*Real.pi by positivity)
      nlinarith only [hP,hQ]

end
end AggarwalHuang
