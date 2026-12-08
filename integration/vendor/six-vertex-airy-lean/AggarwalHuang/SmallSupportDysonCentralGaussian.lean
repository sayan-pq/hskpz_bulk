import AggarwalHuang.SmallSupportDysonPhaseDerivative
import AggarwalHuang.DysonTwoSaddleGaussianFactor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville

/-!
# An exponentially small entire Gaussian-polynomial in the central rectangle
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

set_option maxHeartbeats 1000000

private theorem log_le_three_mul_sub_two {d : ℝ} (hd : 0<d) : Real.log d≤3*d-2 := by
  have h := Real.log_le_sub_one_of_pos (show 0<3*d by positivity)
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hd.ne'] at h
  have hLog : 1≤Real.log 3 := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<3)).2
    (by linarith only [Real.exp_one_lt_d9])
  linarith only [h,hLog]

theorem smallSupport_dysonHeightPhase_central_rectangle_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i,|x i|≤(1/100:ℝ))
    {u v c a : ℝ} (hu : |u|≤(1/20:ℝ)) (hv : 0<v)
    (hMass : dysonHeightMass x u v=criticalCount m)
    (hc : |c|≤(1/10:ℝ)) (ha : |a|≤(11/20:ℝ))
    (hNode : ∀ i,0<dysonDistanceSq (c-x i) a) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    dysonHeightPhase t y x c a-dysonHeightPhase t y x u v≤-N/20 := by
  intro N t y
  have hN : 0<N := criticalCount_pos m
  have huTwo : |u|≤2 := hu.trans (by norm_num)
  have hDs (i : Fin (m+1)) : 0<dysonDistanceSq (u-x i) v :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hDLower (i : Fin (m+1)) : (9/10:ℝ)≤dysonDistanceSq (u-x i) v :=
    (smallSupport_dysonDistanceSq_bounds hx huTwo hDs hMass i).1
  have hLogLower (i : Fin (m+1)) : -(1/9:ℝ)≤Real.log (dysonDistanceSq (u-x i) v) := by
    have hInv : (dysonDistanceSq (u-x i) v)⁻¹≤10/9 :=
      (inv_anti₀ (by norm_num : (0:ℝ)<9/10) (hDLower i)).trans_eq (by norm_num)
    have h := Real.one_sub_inv_le_log_of_pos (hDs i)
    linarith only [h,hInv]
  have hCNode (i : Fin (m+1)) : |c-x i|≤(11/100:ℝ) :=
    (abs_sub c (x i)).trans ((add_le_add hc (hx i)).trans_eq (by norm_num))
  have hCSq (i : Fin (m+1)) : (c-x i)^2≤(11/100:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCNode i) 2
  have hLog (i : Fin (m+1)) :
      Real.log (dysonDistanceSq (c-x i) a)-Real.log (dysonDistanceSq (u-x i) v)≤
        3*((11/100:ℝ)^2+a^2)-17/9 := by
    have h := log_le_three_mul_sub_two (hNode i)
    unfold dysonDistanceSq at h
    change Real.log ((c-x i)^2+a^2)-Real.log (dysonDistanceSq (u-x i) v)≤_
    linarith only [h,hLogLower i,hCSq i]
  have hSum : (∑ i,Real.log (dysonDistanceSq (c-x i) a))-
      (∑ i,Real.log (dysonDistanceSq (u-x i) v))≤N*(3*((11/100:ℝ)^2+a^2)-17/9) := by
    have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hLog i)
    rw [Finset.sum_sub_distrib] at h
    convert h using 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold N criticalCount
    push_cast
    ring
  have hY : |y|≤(11/100:ℝ) := by
    have hOffset := smallSupport_dysonGraphEdge_offset_abs_le hx hv hMass
    have hTriangle := abs_sub_le y (2*u) 0
    change |y-2*u|≤1/100 at hOffset
    simp only [sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hTriangle
    linarith only [hTriangle,hOffset,hu]
  have hCY : |c-y|≤(21/100:ℝ) :=
    (abs_sub c y).trans ((add_le_add hc hY).trans_eq (by norm_num))
  have hCYSq : (c-y)^2≤(21/100:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hCY 2
  have hASq : a^2≤(11/20:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hRad := (smallSupport_dysonSaddle_norm_bounds hx hv hMass).2
  have hVSq : v^2≤(101/100:ℝ)^2 := by
    have hIm := Complex.abs_im_le_norm ((u:ℂ)+(v:ℂ)*I)
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add,abs_of_pos hv] at hIm
    exact pow_le_pow_left₀ hv.le (hIm.trans hRad) 2
  have hPhase : dysonHeightPhase t y x c a-dysonHeightPhase t y x u v=
      (N/2)*((c-y)^2-a^2-(u-y)^2+v^2)+
        (1/2)*((∑ i,Real.log (dysonDistanceSq (c-x i) a))-
          ∑ i,Real.log (dysonDistanceSq (u-x i) v)) := by
    unfold dysonHeightPhase t
    field_simp [hN.ne']
    ring
  rw [hPhase]
  have hSumHalf := mul_le_mul_of_nonneg_left hSum (by norm_num : (0:ℝ)≤1/2)
  have hCYMul := mul_le_mul_of_nonneg_left hCYSq hN.le
  have hAMul := mul_le_mul_of_nonneg_left hASq hN.le
  have hVMul := mul_le_mul_of_nonneg_left hVSq hN.le
  have hSq := mul_nonneg hN.le (sq_nonneg (u-y))
  nlinarith only [hSumHalf,hCYMul,hAMul,hVMul,hSq,hN.le]

theorem norm_smallSupport_centralGaussian_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i|≤(1/100:ℝ)) {u v : ℝ} (hu : |u|≤(1/20:ℝ)) (hv : 0<v)
    (hMass : dysonHeightMass x u v=criticalCount m) (w : ℂ)
    (hc : |w.re|≤(1/10:ℝ)) (ha : |w.im|≤(11/20:ℝ)) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    ‖Complex.exp (-finiteDysonPhase t y x (verticalLinePoint u v))*F w‖≤Real.exp (-N/20) := by
  intro N t y F
  by_cases hNode : ∀ i,w≠(x i:ℂ)
  · have hD (i : Fin (m+1)) : 0<dysonDistanceSq (w.re-x i) w.im := by
      have hN : 0<‖w-(x i:ℂ)‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hNode i)))
      rw [Complex.sq_norm] at hN
      simpa only [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,
        Complex.sub_im,Complex.ofReal_im,sub_zero,dysonDistanceSq,pow_two] using hN
    have hPhase := smallSupport_dysonHeightPhase_central_rectangle_le hx hu hv hMass hc ha hD
    dsimp only at hPhase
    rw [dysonHeightPhase_eq_phase_re,dysonHeightPhase_eq_phase_re] at hPhase
    have hW : ((w.re:ℂ)+I*(w.im:ℂ))=w := by rw [mul_comm I,Complex.re_add_im]
    have hS : ((u:ℂ)+I*(v:ℂ))=verticalLinePoint u v := by unfold verticalLinePoint; ring
    rw [hW,hS] at hPhase
    unfold F
    rw [←exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y w hNode,←Complex.exp_add,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.add_re,Complex.neg_re]
    linarith only [hPhase]
  · push_neg at hNode
    obtain ⟨i,hi⟩ := hNode
    have hF : F w=0 := by
      unfold F gaussianInverseHeatIntegrand dysonStartingPolynomial
      rw [hi,Lagrange.eval_nodal_at_node (v:=fun j : Fin (m+1) => (x j:ℂ)) (Finset.mem_univ i),zero_mul]
    rw [hF,mul_zero,norm_zero]
    exact Real.exp_nonneg _


theorem norm_smallSupport_centralGaussian_deriv_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i|≤(1/100:ℝ)) {u v : ℝ} (hu : |u|≤(1/20:ℝ)) (hv : 0<v)
    (hMass : dysonHeightMass x u v=criticalCount m) {a : ℝ} (ha : |a|≤v/2) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    ‖Complex.exp (-finiteDysonPhase t y x (verticalLinePoint u v))*
      deriv F (verticalLinePoint u a)‖≤100*Real.exp (-N/20) := by
  intro N t y F
  let A := Complex.exp (-finiteDysonPhase t y x (verticalLinePoint u v))
  let G (w : ℂ) := A*F w
  let W := verticalLinePoint u a
  have hFC : Differentiable ℂ F := differentiable_gaussianInverseHeatIntegrand _ _ _
  have hGC : Differentiable ℂ G := fun w => (hFC w).const_mul A
  have hRad := (smallSupport_dysonSaddle_norm_bounds hx hv hMass).2
  have hvHi : v≤101/100 := by
    have h := Complex.abs_im_le_norm ((u:ℂ)+(v:ℂ)*I)
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add,abs_of_pos hv] at h
    exact h.trans hRad
  have hSphere (z : ℂ) (hz : z∈Metric.sphere W (1/100:ℝ)) : ‖G z‖≤Real.exp (-N/20) := by
    have hNorm : ‖z-W‖=1/100 := by simpa only [Metric.mem_sphere,dist_eq_norm] using hz
    have hRe := Complex.abs_re_le_norm (z-W)
    rw [Complex.sub_re,show W.re=u from verticalLinePoint_re _ _,hNorm] at hRe
    have hIm := Complex.abs_im_le_norm (z-W)
    rw [Complex.sub_im,show W.im=a from verticalLinePoint_im _ _,hNorm] at hIm
    have hTriRe := abs_sub_le z.re u 0
    have hTriIm := abs_sub_le z.im a 0
    simp only [sub_zero] at hTriRe hTriIm
    exact norm_smallSupport_centralGaussian_le hx hu hv hMass z
      (by linarith only [hRe,hTriRe,hu]) (by linarith only [hIm,hTriIm,ha,hvHi])
  have hBound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/100) hGC.diffContOnCl hSphere
  have hDeriv : deriv G W=A*deriv F W := ((hFC W).hasDerivAt.const_mul A).deriv
  rw [hDeriv] at hBound
  exact hBound.trans_eq (by ring)

end
end AggarwalHuang
