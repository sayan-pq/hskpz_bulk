import AggarwalHuang.DysonTwoSaddleNonlocalSeparation
import AggarwalHuang.SmallSupportDysonDescentPhase
import AggarwalHuang.DysonGaussianTailRemainder

/-!
# The nonlocal two-observation kernel remainder
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def dysonTwoSaddleGraphKernelIntegrand {n : ℕ} (t u₁ v₁ u₂ v₂ : ℝ)
    (x : Fin n → ℝ) (a : ℝ) (z : ℂ) : ℂ :=
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let s₁ := (u₁:ℂ)+(v₁:ℂ)*I
  let s₂ := (u₂:ℂ)+(v₂:ℂ)*I
  let γ := dysonPairDescentGraph u₁ v₁
  γ.velocity a*Complex.exp ((finiteDysonPhase t y₁ x (γ.path a)-finiteDysonPhase t y₁ x s₁)-
    (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x s₂))/(γ.path a-z)

theorem norm_dysonTwoSaddleGraphKernelIntegrand_le_of_phase {n : ℕ} (x : Fin n → ℝ)
    (t u₁ v₁ u₂ v₂ a : ℝ) (z : ℂ) {D : ℝ}
    (hSep : (1/32:ℝ)≤‖(dysonPairDescentGraph u₁ v₁).path a-z‖)
    (hPhase : ((finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x ((dysonPairDescentGraph u₁ v₁).path a)-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x ((u₁:ℂ)+(v₁:ℂ)*I))-
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x ((u₂:ℂ)+(v₂:ℂ)*I))).re≤D) :
    ‖dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x a z‖≤64*Real.exp D := by
  have hV := norm_dysonPairDescentGraph_velocity_le u₁ v₁ a
  unfold dysonTwoSaddleGraphKernelIntegrand
  rw [norm_div,norm_mul,Complex.norm_exp]
  refine ((div_le_div_of_nonneg_right
    (mul_le_mul hV (Real.exp_le_exp.mpr hPhase) (Real.exp_nonneg _) (by norm_num))
      (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<1/32) hSep)).trans_eq ?_
  ring

theorem norm_smallSupport_twoSaddle_graphKernel_circle_scaled_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ a : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) (ha : |a|≤(1/8:ℝ))
    (z : ℂ) (hRe : z.re≤u₂-1/16+v₂/2)
    (hCircle : z.re^2+z.im^2=(u₂-1/16+v₂/2)^2+(1/8:ℝ)^2) :
    criticalCount m*‖dysonTwoSaddleGraphKernelIntegrand (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x a z‖≤3932160 := by
  let N := criticalCount m
  let t := N⁻¹
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let s₁ := (u₁:ℂ)+(v₁:ℂ)*I
  let s₂ := (u₂:ℂ)+(v₂:ℂ)*I
  have hN : 0<N := criticalCount_pos m
  have hReal : |u₂-u₁|≤|v₁-v₂|/4 := by
    have h := smallSupport_dysonSaddle_real_sub_abs_le_height_sub_abs hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
      (hMass₁.trans hMass₂.symm)
    linarith only [h]
  have hSep := dysonTwoSaddle_circle_separation hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hReal ha z hRe hCircle
  have hW := smallSupport_finiteDysonPhase_descentGraph_le_saddle hx
    (by linarith only [hu₁] : 0≤u₁) hv₁ hv₁' hMass₁ a
  have hZ := smallSupport_finiteDysonPhase_far_circle hx
    (by linarith only [hu₂] : 0≤u₂) hv₂ hv₂' hMass₂ hCircle hRe
  dsimp only at hW hZ
  rw [Complex.re_add_im] at hZ
  have hPhase : ((finiteDysonPhase t y₁ x ((dysonPairDescentGraph u₁ v₁).path a)-finiteDysonPhase t y₁ x s₁)-
      (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x s₂)).re≤ -N/61440 := by
    simp only [Complex.sub_re]
    change (finiteDysonPhase t y₁ x ((dysonPairDescentGraph u₁ v₁).path a)).re≤(finiteDysonPhase t y₁ x s₁).re at hW
    change N/61440≤(finiteDysonPhase t y₂ x z).re-(finiteDysonPhase t y₂ x s₂).re at hZ
    linarith only [hW,hZ]
  have h := norm_dysonTwoSaddleGraphKernelIntegrand_le_of_phase x t u₁ v₁ u₂ v₂ a z hSep hPhase
  have hExp : N*Real.exp (-N/61440)≤61440 := by
    have h1 : N/61440≤Real.exp (N/61440) := by linarith only [Real.add_one_le_exp (N/61440)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-N/61440))
    rw [← Real.exp_add,show N/61440+-N/61440=0 by ring,Real.exp_zero] at h2
    nlinarith only [h2]
  have h' := mul_le_mul_of_nonneg_left h hN.le
  nlinarith only [h',hExp]

theorem norm_smallSupport_twoSaddle_graphKernel_tail_scaled_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ a : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) (ha : (1/8:ℝ)≤|a|)
    (z : ℂ) (hz : dysonPairAscentPoint u₂ v₂ z) :
    let N := criticalCount m
    N*‖dysonTwoSaddleGraphKernelIntegrand N⁻¹ u₁ v₁ u₂ v₂ x a z‖≤
      64*(N*(|a|+7)*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2))) := by
  intro N
  let t := N⁻¹
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let s₁ := (u₁:ℂ)+(v₁:ℂ)*I
  let s₂ := (u₂:ℂ)+(v₂:ℂ)*I
  have hN : 0<N := criticalCount_pos m
  have hReal : |u₂-u₁|≤|v₁-v₂|/4 := by
    have h := smallSupport_dysonSaddle_real_sub_abs_le_height_sub_abs hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
      (hMass₁.trans hMass₂.symm)
    linarith only [h]
  have hSep := dysonTwoSaddle_far_separation hv₁ hv₂ hv₁' hv₂' hReal ha z hz
  have hW := smallSupport_finiteDysonPhase_far_vertical hx (by linarith only [hu₁] : 0≤u₁)
    hv₁ hv₁' hMass₁ ha
  have hZ := smallSupport_finiteDysonPhase_ascentPoint_ge_saddle hx (by linarith only [hu₂] : 0≤u₂)
    hv₂ hv₂' hMass₂ z hz
  dsimp only at hW hZ
  have hPath : (dysonPairDescentGraph u₁ v₁).path a=
      ((u₁+1/16-v₁/2:ℝ):ℂ)+(a:ℂ)*I := by
    change (dysonPairDescentReal u₁ v₁ a:ℂ)+(a:ℂ)*I=_
    rw [dysonPairDescentReal_eq_constant ha]
  have hPhase : ((finiteDysonPhase t y₁ x ((dysonPairDescentGraph u₁ v₁).path a)-finiteDysonPhase t y₁ x s₁)-
      (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x s₂)).re≤ -(N/50)*(a^2-(1/8:ℝ)^2) := by
    rw [hPath]
    simp only [Complex.sub_re]
    change (finiteDysonPhase t y₁ x (((u₁+1/16-v₁/2:ℝ):ℂ)+(a:ℂ)*I)).re-
      (finiteDysonPhase t y₁ x s₁).re≤_ at hW
    change (finiteDysonPhase t y₂ x s₂).re≤(finiteDysonPhase t y₂ x z).re at hZ
    linarith only [hW,hZ,hN]
  have h := norm_dysonTwoSaddleGraphKernelIntegrand_le_of_phase x t u₁ v₁ u₂ v₂ a z hSep hPhase
  have h' := mul_le_mul_of_nonneg_left h hN.le
  have hPref := mul_le_mul_of_nonneg_left (show (1:ℝ)≤|a|+7 by linarith only [abs_nonneg a])
    (show 0≤64*N*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2)) by positivity)
  nlinarith only [h',hPref]

end
end AggarwalHuang
