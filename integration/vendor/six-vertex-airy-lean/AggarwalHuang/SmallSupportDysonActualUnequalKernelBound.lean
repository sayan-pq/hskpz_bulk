import AggarwalHuang.SmallSupportDysonTwoSaddleUnequalWholeRemainder
import AggarwalHuang.DysonTwoSaddleActualKernel
import AggarwalHuang.DysonTwoSaddleKernelResidueBound
import AggarwalHuang.SmallSupportDysonEnclosingGeometry

/-!
# Inverse-distance decay of the actual near-edge finite Dyson kernel
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 2000000
attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand
attribute [local irreducible] dysonTwoSaddleGraphKernelRemainder
attribute [local irreducible] dysonTwoSaddleKernelGauge

/-- Arbitrary positive near-edge saddle heights satisfy an inverse-distance
kernel bound with an explicit ratio of their heights. -/
theorem norm_smallSupport_dysonDeformedKernel_twoSaddle_unequal_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0≤u₁) (hu₂ : 0≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let Q := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
    ‖Q*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤4000000000*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro t y₁ y₂ Q
  let A := (v₁+v₂)/min v₁ v₂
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
  have hRem := norm_smallSupport_twoSaddle_graphContour_remainder_unequal_le hx hu₁' hu₂' hv₁ hv₂ hv₁' hv₂'
    hMass₁ hMass₂ hY hrP hrHi hSP hbHi hAlpha Γ hPath hConj hRight hLeft hGeomL hGeomU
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
  have hRes := (norm_smallSupport_dysonTwoSaddle_kernelResidue_le hx ht hu₁'.1 hu₂'.1 hv₁ hv₂ hv₁' hv₂'
    hMass₁' hMass₂' hY ha Γ hNodes hLeft hRight (fun q => congrFun hConj q)).2
  have hRes' : ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)*(Q*R)‖≤1/|y₂-y₁| := by
    simpa only [Q,R,Fy,Fz,dysonTwoSaddleKernelGauge,stieltjesSpectralPoint,div_eq_mul_inv,mul_comm] using hRes
  have hK : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<4*Real.pi^2)]
    exact inv_le_one_of_one_le₀ (by nlinarith only [Real.pi_gt_three])
  have hBound : ‖Q*(dysonDeformedKernel t x y₁ y₂:ℂ)‖≤3000000000+(10200*Real.pi*A+1)/|y₂-y₁| := by
    have hRest : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹*
        Γ.integral (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume)‖≤
        3000000000+10200*Real.pi*A/|y₂-y₁| := by
      rw [norm_mul]
      exact (mul_le_mul hK hRem (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
    change Q*(dysonDeformedKernel t x y₁ y₂:ℂ)=
      (((2*Real.pi*t:ℝ):ℂ)*I)⁻¹*(Q*R)-
        ((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume) at hEq
    rw [hEq]
    refine (norm_sub_le _ _).trans ((add_le_add hRes' hRest).trans_eq ?_)
    ring
  have hD : 0 < |y₂-y₁| := abs_pos.mpr (sub_ne_zero.mpr hY.symm)
  have hObs := smallSupport_dysonGraphEdge_sub_abs_le_abs_height_sub hx hu₁' hu₂' hv₁ hv₂ hMass₁ hMass₂
  have hAbs : |v₁-v₂|≤v₁+v₂ := by rw [abs_sub_le_iff]; constructor <;> linarith only [hv₁,hv₂]
  have hSum : v₁+v₂≤(1/8:ℝ) := by linarith only [hv₁',hv₂']
  have hObs' : |y₂-y₁|≤1 := by
    calc
      _ ≤ 3*(v₁+v₂)*|v₁-v₂| := hObs
      _ ≤ 3*(1/8:ℝ)*(1/8:ℝ) := by
        have hA := mul_le_mul hSum (hAbs.trans hSum) (abs_nonneg (v₁-v₂)) (by norm_num : (0:ℝ)≤1/8)
        nlinarith only [hA]
      _ ≤ 1 := by norm_num
  apply hBound.trans
  apply (le_div_iff₀ hD).2
  have hPi := Real.pi_lt_four.le
  have hA : 2≤A := by
    dsimp only [A]
    apply (le_div_iff₀ (lt_min hv₁ hv₂)).2
    linarith only [min_le_left v₁ v₂,min_le_right v₁ v₂]
  have hPiA := mul_le_mul_of_nonneg_right hPi (show 0≤10200*A by positivity)
  have hMain := mul_le_mul_of_nonneg_left hObs' (by norm_num : (0:ℝ)≤3000000000)
  have hCancel : ((10200*Real.pi*A+1)/|y₂-y₁|)*|y₂-y₁|=10200*Real.pi*A+1 :=
    div_mul_cancel₀ _ hD.ne'
  rw [add_mul,hCancel]
  dsimp only [A] at hA hPiA ⊢
  nlinarith only [hMain,hPiA,hA]

end
end AggarwalHuang
