import AggarwalHuang.DysonVerticalCircleKernel
import AggarwalHuang.SmallSupportDysonGlobalCoordinates
import AggarwalHuang.SmallSupportDysonKernelProductBound

/-!
# The actual Dyson kernel at any two separated interior observations
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

set_option maxHeartbeats 1000000
attribute [local irreducible] dysonTwoSaddleKernelGauge

theorem norm_smallSupport_dysonDeformedKernel_realSeparated_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {u₁ v₁ u₂ v₂ g : ℝ} (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hg : 0<g) (hGap : g≤|u₁-u₂|)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤
      1/|y₂-y₁|+(4096/g+30208/g^2)/(v₁*v₂) := by
  intro t y₁ y₂
  let s₁ := verticalLinePoint u₁ v₁
  let s₂ := verticalLinePoint u₂ v₂
  let r := ‖s₂‖
  let α := Complex.arg s₂
  have hRadius₁ := smallSupport_dysonSaddle_norm_bounds hx hv₁ hMass₁
  have hRadius₂ := smallSupport_dysonSaddle_norm_bounds hx hv₂ hMass₂
  change ‖s₁‖∈Icc (99/100:ℝ) (101/100) at hRadius₁
  change r∈Icc (99/100:ℝ) (101/100) at hRadius₂
  have hu₁Hi : |u₁|≤2 := by
    have h := Complex.abs_re_le_norm s₁
    simp only [s₁,verticalLinePoint_re] at h
    linarith only [h,hRadius₁.2]
  have hv₁Hi : v₁≤2 := by
    have h := Complex.abs_im_le_norm s₁
    simp only [s₁,verticalLinePoint_im] at h
    rw [abs_of_pos hv₁] at h
    linarith only [h,hRadius₁.2]
  have hr : (1/2:ℝ)≤r := by linarith only [hRadius₂.1]
  have hrHi : r≤(3/2:ℝ) := by linarith only [hRadius₂.2]
  have hIm : 0<s₂.im := by simpa only [s₂,verticalLinePoint_im] using hv₂
  have hαZero : α≠0 := fun h => hIm.ne' (Complex.arg_eq_zero_iff.mp h).2
  have hα : α∈Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hIm.le) hαZero.symm,
      Complex.arg_lt_pi_iff.mpr (Or.inr hIm.ne')⟩
  have hCircle : circleMap (0:ℂ) r α=s₂ := by
    rw [circleMap_zero]
    exact Complex.norm_mul_exp_arg_mul_I s₂
  have hu₂Eq : u₂=r*Real.cos α := by
    have h := congrArg Complex.re hCircle
    rw [re_circleMap_zero,verticalLinePoint_re] at h
    exact h.symm
  have hv₂Eq : v₂=r*Real.sin α := by
    have h := congrArg Complex.im hCircle
    rw [im_circleMap_zero,verticalLinePoint_im] at h
    exact h.symm
  exact norm_smallSupport_dysonDeformedKernel_vertical_circle_le hx hxStrict hv₁ hv₁Hi hv₂
    hMass₁ hMass₂ hr hrHi hu₁Hi hα hu₂Eq hv₂Eq hg hGap hY

def separatedDysonKernelConstant (d : ℝ) : ℝ :=
  4/d+4096/(d/3)+30208/(d/3)^2

theorem separatedDysonKernelConstant_pos {d : ℝ} (hd : 0<d) :
    0<separatedDysonKernelConstant d := by unfold separatedDysonKernelConstant; positivity

theorem norm_smallSupport_dysonDeformedKernel_observationSeparated_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {u₁ v₁ u₂ v₂ d : ℝ} (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hd : 0<d)
    (hGap : d≤|dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤
      separatedDysonKernelConstant d/(v₁*v₂) := by
  intro t y₁ y₂
  change d≤|y₂-y₁| at hGap
  have hDist := smallSupport_dysonGraphEdge_sub_abs_le_three_re_sub_abs hx hv₁ hv₂ hMass₁ hMass₂
  have hRealGap : d/3≤|u₁-u₂| := by
    rw [abs_sub_comm u₁ u₂]
    change |y₂-y₁|≤3*|u₂-u₁| at hDist
    linarith only [hDist,hGap]
  have hY : y₁≠y₂ := by intro h; rw [h,sub_self,abs_zero] at hGap; linarith only [hGap,hd]
  have hK := norm_smallSupport_dysonDeformedKernel_realSeparated_le hx hxStrict hv₁ hv₂ hMass₁ hMass₂
    (show 0<d/3 by positivity) hRealGap hY
  dsimp only at hK
  have hRad₁ := (smallSupport_dysonSaddle_norm_bounds hx hv₁ hMass₁).2
  have hRad₂ := (smallSupport_dysonSaddle_norm_bounds hx hv₂ hMass₂).2
  have hvHi (u v : ℝ) (hv : 0<v) (h : ‖(u:ℂ)+(v:ℂ)*I‖≤101/100) : v≤2 := by
    have hIm := Complex.abs_im_le_norm ((u:ℂ)+(v:ℂ)*I)
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add,abs_of_pos hv] at hIm
    linarith only [hIm,h]
  have hProd : v₁*v₂≤4 := by nlinarith only [hvHi u₁ v₁ hv₁ hRad₁,hvHi u₂ v₂ hv₂ hRad₂,hv₁,hv₂]
  have hInv : 1/|y₂-y₁|≤(4/d)/(v₁*v₂) := by
    have h₁ : 1/|y₂-y₁|≤1/d := one_div_le_one_div_of_le hd hGap
    apply h₁.trans
    apply (le_div_iff₀ (mul_pos hv₁ hv₂)).2
    calc
      1/d*(v₁*v₂)=(v₁*v₂)/d := by ring
      _ ≤ 4/d := div_le_div_of_nonneg_right hProd hd.le
  refine hK.trans ((add_le_add_left hInv _).trans_eq ?_)
  unfold separatedDysonKernelConstant
  ring

theorem norm_smallSupport_dysonDeformedKernel_reverseProduct_observationSeparated_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {u₁ v₁ u₂ v₂ d : ℝ} (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hd : 0<d)
    (hGap : d≤|dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖(dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)‖≤
      (separatedDysonKernelConstant d)^2/(v₁^2*v₂^2) := by
  intro t y₁ y₂
  let Q₁ := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
  let Q₂ := dysonTwoSaddleKernelGauge t u₂ v₂ u₁ v₁ x
  have hQ : Q₁*Q₂=1 := dysonTwoSaddleKernelGauge_mul_reverse _ _ _ _ _ _
  have h₁ := norm_smallSupport_dysonDeformedKernel_observationSeparated_le hx hxStrict
    hv₁ hv₂ hMass₁ hMass₂ hd hGap
  have h₂ := norm_smallSupport_dysonDeformedKernel_observationSeparated_le hx hxStrict
    hv₂ hv₁ hMass₂ hMass₁ hd (by simpa only [abs_sub_comm] using hGap)
  dsimp only at h₁ h₂
  have hIdent : (dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)=
      (Q₁*(dysonDeformedKernel t x y₁ y₂:ℂ))*(Q₂*(dysonDeformedKernel t x y₂ y₁:ℂ)) := by
    calc
      _ = (Q₁*Q₂)*((dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)) := by rw [hQ,one_mul]
      _ = _ := by ring
  rw [hIdent,norm_mul]
  exact (mul_le_mul h₁ h₂ (norm_nonneg _)
    (div_nonneg (separatedDysonKernelConstant_pos hd).le (mul_pos hv₁ hv₂).le)).trans_eq (by ring)

end
end AggarwalHuang
