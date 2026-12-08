import AggarwalHuang.SmallSupportDysonTwoSaddleUniformWholeRemainder
import AggarwalHuang.DysonTwoSaddleActualKernel
import AggarwalHuang.DysonTwoSaddleUniformResidue
import AggarwalHuang.SmallSupportDysonEnclosingGeometry

/-!
# Uniform control of the actual near-edge finite Dyson kernel
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 2000000
attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand
attribute [local irreducible] dysonTwoSaddleGraphKernelRemainder
attribute [local irreducible] dysonTwoSaddleKernelGauge

/-- Near-edge observations above the microscopic saddle scale satisfy
a uniform kernel bound, including coincident observations. -/
theorem norm_smallSupport_dysonDeformedKernel_twoSaddle_uniform_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0≤u₁) (hu₂ : 0≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hNv : 1≤criticalCount m*(min v₁ v₂)^3) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let Q := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
    ‖Q*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤4000000000*criticalCount m := by
  intro t y₁ y₂ Q
  have ht : 0<t := inv_pos.mpr (criticalCount_pos m)
  have hU₁ := (smallSupport_dysonRightSaddle_bounds hx hu₁ hv₁ hv₁'.le hMass₁).1
  have hU₂ := (smallSupport_dysonRightSaddle_bounds hx hu₂ hv₂ hv₂'.le hMass₂).1
  have hu₁' : u₁∈Icc (3/4:ℝ) (5/4) := by constructor <;> linarith only [hU₁.1,hU₁.2]
  have hu₂' : u₂∈Icc (3/4:ℝ) (5/4) := by constructor <;> linarith only [hU₂.1,hU₂.2]
  let s := u₂-1/16+v₂/2
  let b := u₂+v₂/2
  let z₀ := (s:ℂ)+((1/8:ℝ):ℂ)*I
  let r := ‖z₀‖
  let α := Complex.arg z₀
  have hSP : 0<s := by dsimp only [s]; linarith only [hU₂.1,hv₂]
  have hZim : 0<z₀.im := by norm_num [z₀,Complex.add_im,Complex.mul_im]
  have hrP : 0<r := norm_pos_iff.mpr (fun he => by simpa [he] using hZim)
  have hAlpha : α∈Icc 0 Real.pi := ⟨Complex.arg_nonneg_iff.2 hZim.le,Complex.arg_le_pi _⟩
  have hbHi : b≤2 := by dsimp only [b]; linarith only [hU₂.2,hv₂']
  obtain ⟨Γ,hNodes,hGeomU,hGeomL,hPath,hConj,hRight,hLeft,hrHi⟩ :=
    exists_smallSupport_dysonTiltedContour_with_ascentGeometry hx hu₂ hv₂ hv₂'.le hMass₂
  have hRem := norm_smallSupport_twoSaddle_graphContour_remainder_uniform_le hx hu₁' hu₂' hv₁ hv₂ hv₁' hv₂'
    hMass₁ hMass₂ hNv hrP hrHi hSP hbHi hAlpha Γ hPath hConj hRight hLeft hGeomL hGeomU
  dsimp only at hRem
  let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
  let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
  let R := Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then Fy w/Fz w else 0)
  have ha : -r<s := by linarith only [hrP,hSP]
  have hab : -r<b := by
    have hSB : s<b := by dsimp only [s,b]; linarith
    exact ha.trans hSB
  have hEq := smallSupport_dysonDeformedKernel_eq_twoSaddle_contour hx hxStrict ht hu₁'.1 hu₂'.1
    hv₁ hv₂ hv₁' hv₂' (hMass₁.trans hMass₂.symm) hab Γ hNodes hLeft hRight (fun q => congrFun hConj q)
  dsimp only at hEq
  have hMass₁' : dysonHeightMass x u₁ v₁=t⁻¹ := by rw [show t⁻¹=criticalCount m from inv_inv _]; exact hMass₁
  have hMass₂' : dysonHeightMass x u₂ v₂=t⁻¹ := by rw [show t⁻¹=criticalCount m from inv_inv _]; exact hMass₂
  have hRes := (norm_smallSupport_dysonTwoSaddle_kernelResidue_uniform_le hx ht hu₁'.1 hu₂'.1 hv₁ hv₂ hv₁' hv₂'
    hMass₁' hMass₂' ha Γ hNodes hLeft hRight (fun q => congrFun hConj q))
  have hRes' : ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)*(Q*R)‖≤criticalCount m := by
    simpa only [Q,R,Fy,Fz,t,inv_inv] using hRes
  have hK : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<4*Real.pi^2)]
    exact inv_le_one_of_one_le₀ (by nlinarith only [Real.pi_gt_three])
  have hBound : ‖Q*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤criticalCount m+3000000000+400*Real.pi*criticalCount m*min v₁ v₂ := by
    have hRest : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹*
        Γ.integral (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume)‖≤
        3000000000+400*Real.pi*criticalCount m*min v₁ v₂ := by
      rw [norm_mul]
      exact (mul_le_mul hK hRem (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
    change Q*(dysonDeformedKernel t x y₁ y₂:ℂ)=
      (((2*Real.pi*t:ℝ):ℂ)*I)⁻¹*(Q*R)-
        ((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume) at hEq
    rw [hEq]
    refine (norm_sub_le _ _).trans ((add_le_add hRes' hRest).trans_eq ?_)
    ring
  have hN : 1≤criticalCount m := by
    unfold criticalCount
    linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hV : min v₁ v₂≤1 := (min_le_left _ _).trans (by linarith only [hv₁'])
  have hPi : Real.pi≤4 := Real.pi_lt_four.le
  have hTerm : 400*Real.pi*criticalCount m*min v₁ v₂≤1600*criticalCount m := by
    calc
      _ ≤ 400*4*criticalCount m*1 := by gcongr
      _ = _ := by ring
  apply hBound.trans
  nlinarith only [hN,hTerm]

end
end AggarwalHuang
