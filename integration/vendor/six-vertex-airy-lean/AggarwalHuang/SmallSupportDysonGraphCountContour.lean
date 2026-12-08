import AggarwalHuang.DeformedDysonGraphCountContour
import AggarwalHuang.SmallSupportDysonTiltedContour
import AggarwalHuang.DysonTiltedContourCrossings
import AggarwalHuang.DysonFreeConvolutionPhase

/-!
# The actual small-support count mean minus the equilibrium tail
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000

/-- For a near-edge small-support saddle, the actual count error is
exactly a simple-pole integral over the constructed transverse contours.
The reference mass is the actual semicircle free-convolution law. -/
theorem exists_smallSupport_dysonCountMean_sub_freeMass_eq_graphContour {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : StrictMono x) (hX : ∀ i, |x i|≤(1/100:ℝ))
    {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v<(1/16:ℝ))
    (hMass : dysonHeightMass x u v=criticalCount m) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let s := u-1/16+v/2
    let b := u+v/2
    let r := ‖(s:ℂ)+((1/8:ℝ):ℂ)*I‖
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m))
    ∃ Γ : DysonEnclosingContour (-r) b,
      (∀ i, x i∈Ioo (-r) b) ∧
      (∀ q∈Icc s b, Γ.upper.path q=(q:ℂ)+((2*(b-q):ℝ):ℂ)*I) ∧
      (∀ q∈Icc (-r) s, (Γ.upper.path q).re≤s) ∧
      (Γ.lower.path = fun q => conj (Γ.upper.path q)) ∧
      (deformedDysonCountMean t x y:ℂ)-((N*ν.real (Ioi y):ℝ):ℂ) =
        -((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral (fun z =>
          (F z)⁻¹*∫ q : ℝ, γ.velocity q*(deriv F (γ.path q)/(γ.path q-z))) := by
  intro N t y s b r F γ ν
  have hN : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  have hU := (smallSupport_dysonRightSaddle_bounds hX hu hv hv'.le hMass).1
  have hSP : 0<s := by unfold s; linarith only [hU.1,hv]
  have hsU : s<u := by unfold s; linarith only [hv']
  have hub : u<b := by unfold b; linarith only [hv]
  have hrP : 0<r := by
    apply norm_pos_iff.mpr
    intro he
    have h := congrArg Complex.im he
    norm_num [Complex.add_im,Complex.mul_im] at h
  let z₀ := (s:ℂ)+((1/8:ℝ):ℂ)*I
  let α := Complex.arg z₀
  have hZim : 0<z₀.im := by norm_num [z₀,Complex.add_im,Complex.mul_im]
  have hAlpha : α∈Icc 0 Real.pi := ⟨Complex.arg_nonneg_iff.2 hZim.le,Complex.arg_le_pi _⟩
  have hJoin : circleMap (0:ℂ) r α=z₀ := by
    rw [circleMap_zero]
    exact Complex.norm_mul_exp_arg_mul_I z₀
  have hJoinRe : (circleMap (0:ℂ) r α).re=s := by
    rw [hJoin]
    simp only [z₀,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
  obtain ⟨Γ,hNodes,hrLo,hrHi,hPath,hConj,hRight⟩ :=
    exists_smallSupport_dysonTiltedEnclosingContour hX hu hv hv'.le hMass
  have hLeft (q : ℝ) (hq : q∈Icc (-r) s) : (Γ.upper.path q).re≤s := by
    rw [hPath]
    exact re_joinedCirclePath_left_le hrP.le (by linarith only [hrP,hSP]) hAlpha hJoinRe _ hq
  have hConj' (q : ℝ) : Γ.lower.path q=conj (Γ.upper.path q) := congrFun hConj q
  have hAE := dysonTiltedContour_crossings_ae_ne hv hv' Γ hLeft hRight hConj'
  have hXU (i : Fin (m+1)) : x i<u := by linarith only [(abs_le.mp (hX i)).2,hU.1]
  have hVel : AEStronglyMeasurable γ.velocity volume := by
    exact ((Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I).aestronglyMeasurable
  have hbHi : b≤2 := by unfold b; linarith only [hU.2,hv']
  have hEq := deformedDysonCountMean_eq_verticalGraph_contour
    (show -r<b by
      have hb : 0<b := by unfold b; linarith only [hU.1,hv]
      linarith only [hrP,hb]) Γ γ
    (abs_re_dysonPairDescentGraph_path_le u v) hVel
    (norm_dysonPairDescentGraph_velocity_le u v) ht
    (by norm_num : (0:ℝ)<3)
    (show max b 3<4 from max_lt (by linarith only [hbHi]) (by norm_num))
    hx hNodes (fun i => (hX i).trans_lt (by norm_num : (1/100:ℝ)<3)) y hAE.1 hAE.2
  dsimp only at hEq
  have hResidue := dysonTiltedContour_crossing_residue hv hv'
    (show -r<s by linarith only [hrP,hSP]) Γ hLeft hRight hConj' x ht hXU y
  have hRe (z : ℂ) : (γ.path z.im).re=dysonPairDescentReal u v z.im := by
    simp only [γ,dysonPairDescentGraph,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
  simp only [hRe] at hEq
  rw [hResidue] at hEq
  have hMass' : dysonHeightMass x u v=t⁻¹ := by rw [show t⁻¹=N from inv_inv N]; exact hMass
  have hPhase := im_finiteDysonPhase_at_saddle_eq_freeConvolution_tail x ht hv hX hMass'
  change (finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).im=Real.pi*N*ν.real (Ioi y) at hPhase
  rw [hPhase] at hEq
  have hCoeff : (2*Real.pi*I:ℂ)⁻¹*((((2*(Real.pi*N*ν.real (Ioi y)):ℝ):ℂ))*I) =
      ((N*ν.real (Ioi y):ℝ):ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]
  rw [hCoeff] at hEq
  refine ⟨Γ,hNodes,hRight,hLeft,hConj,?_⟩
  linear_combination hEq

end
end AggarwalHuang
