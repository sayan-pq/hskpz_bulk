import AggarwalHuang.SmallSupportDysonWholeCountRemainder
import AggarwalHuang.SmallSupportDysonEnclosingGeometry
import AggarwalHuang.DysonPairRightCompactCount
import AggarwalHuang.DeformedDysonGraphCountContour
import AggarwalHuang.DysonFreeConvolutionPhase

/-!
# A uniform near-edge count-mean error for small deterministic starts
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 2000000

/-- Above the microscopic edge scale, the true deformed Dyson count mean
differs from its semicircle free-convolution tail by an absolute constant. -/
theorem abs_smallSupport_dysonCountMean_sub_freeMass_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : StrictMono x) (hX : ∀ i, |x i|≤(1/100:ℝ))
    {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v<(1/16:ℝ))
    (hMass : dysonHeightMass x u v=criticalCount m)
    (hNv : 1≤criticalCount m*v^3) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x)
      (mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m))
    |deformedDysonCountMean t x y-N*ν.real (Ioi y)|≤3000000000 := by
  intro N t y ν
  let s := u-1/16+v/2
  let b := u+v/2
  let z₀ := (s:ℂ)+((1/8:ℝ):ℂ)*I
  let r := ‖z₀‖
  let α := Complex.arg z₀
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
  let γ := dysonPairDescentGraph u v
  let G := gaussianGraphSimplePoleRemainder γ (dysonStartingPolynomial x) t y
  have hN : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  have hU := (smallSupport_dysonRightSaddle_bounds hX hu hv hv'.le hMass).1
  have hu' : u∈Icc (3/4:ℝ) (5/4) := by constructor <;> linarith only [hU.1,hU.2]
  have hSP : 0<s := by unfold s; linarith only [hU.1,hv]
  have hZim : 0<z₀.im := by norm_num [z₀,Complex.add_im,Complex.mul_im]
  have hrP : 0<r := norm_pos_iff.mpr (fun he => by simpa [he] using hZim)
  have hAlpha : α∈Icc 0 Real.pi := ⟨Complex.arg_nonneg_iff.2 hZim.le,Complex.arg_le_pi _⟩
  have hbHi : b≤2 := by unfold b; linarith only [hU.2,hv']
  obtain ⟨Γ,hNodes,hGeomU,hGeomL,hPath,hConj,hRight,hLeft,hrHi⟩ :=
    exists_smallSupport_dysonTiltedContour_with_ascentGeometry hX hu hv hv'.le hMass
  have hAS : -r≤s := by linarith only [hrP,hSP]
  have hLocal := smallSupport_right_compact_count_bounds hX hu' hv hv' hMass hNv Γ hAS hRight hLeft hConj
  dsimp only at hLocal
  have hBound := norm_smallSupport_graphContour_remainder_le_of_local_bounds
    hX hu hv hv' hMass hrP hrHi hSP hbHi hAlpha Γ hPath hConj hRight hLeft hGeomL hGeomU hLocal.1 hLocal.2
  dsimp only at hBound
  change ‖Γ.integral G‖≤3000000000 at hBound
  have hConj' (q : ℝ) : Γ.lower.path q=conj (Γ.upper.path q) := congrFun hConj q
  have hAE := dysonTiltedContour_crossings_ae_ne hv hv' Γ hLeft hRight hConj'
  have hXU (i : Fin (m+1)) : x i<u := by linarith only [(abs_le.mp (hX i)).2,hU.1]
  have hVel : AEStronglyMeasurable γ.velocity volume :=
    ((Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I).aestronglyMeasurable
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
  change (deformedDysonCountMean t x y:ℂ) = ((N*ν.real (Ioi y):ℝ):ℂ)-
    ((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral G at hEq
  have hError : ((deformedDysonCountMean t x y-N*ν.real (Ioi y):ℝ):ℂ) =
      -((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral G := by
    rw [Complex.ofReal_sub,hEq]
    ring
  have hK : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<4*Real.pi^2)]
    exact inv_le_one_of_one_le₀ (by nlinarith only [Real.pi_gt_three])
  calc
    |deformedDysonCountMean t x y-N*ν.real (Ioi y)| =
        ‖((deformedDysonCountMean t x y-N*ν.real (Ioi y):ℝ):ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs]
    _ = ‖((4*Real.pi^2:ℝ):ℂ)⁻¹‖*‖Γ.integral G‖ := by rw [hError,norm_mul,norm_neg]
    _ ≤ 1*3000000000 := mul_le_mul hK hBound (norm_nonneg _) (by norm_num)
    _ = 3000000000 := by norm_num

end
end AggarwalHuang
