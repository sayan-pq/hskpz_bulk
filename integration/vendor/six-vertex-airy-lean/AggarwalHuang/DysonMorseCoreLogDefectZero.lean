import AggarwalHuang.DysonArcPoleDefectDerivative
import AggarwalHuang.DysonMorseSegmentGeometry
import AggarwalHuang.DysonMorseNativeCoordinate
import AggarwalHuang.DysonMorseRayBounds

/-! # The genuine left far-arm defect vanishes on its own open Morse core

Real-phase separation excludes the far arc.  The actual inverse Morse growth
keeps the endpoint logarithms on their principal branches.  Constancy then
transfers the proved graph-boundary value at the saddle; no winding bound or
Jordan assertion is used.
-/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dysonMorse_left_far_arc_log_defect_zero_on_core {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) (hrSmall : r ≤ v/6400)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target) (c : ℂ)
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (γ : VerticalGraph) (hSaddle : γ.path v=stieltjesSpectralPoint u v)
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hLeft : ∀ q ∈ Icc a b,(U.path q).re < (γ.path (U.path q).im).re)
    (hStart : U.path a=dysonMorseRay G c (-r))
    (hRemote : (U.path b).re < u-4*r)
    (hRealPhase : ∀ q ∈ Icc a b,
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re+
        ‖dysonSaddleHessian x u v‖*r^2/2 ≤
          (finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)).re) :
    ∀ p ∈ Ioo (-r) r,nativeSimplePoleLogDefect U (dysonMorseRay G c p)=0 := by
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let κ := ‖dysonSaddleHessian x u v‖
  let P := dysonMorseRay G c
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hcU : ‖c‖ ≤ (8/7:ℝ) := by rw [hc];norm_num
  have hPoint (p : ℝ) (hp : |p| ≤ r) := dysonMorseRay_point_data x hv G hG hSrc hTarget hcU hrSmall hp
  have hNorm (p : ℝ) (hp : |p| ≤ r) : ‖P p-s‖ ≤ 2*|p| := by
    have hs : s ∈ ball s (v/400) := mem_ball_self (by positivity)
    have h := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs (hPoint p hp).2.1).2
    have hCZero : dysonSaddleMorseCoordinate x t u v s=0 :=
      (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
    rw [(hPoint p hp).2.2,hCZero,
      sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,hc,mul_one] at h
    exact h
  have hCoreRe (p : ℝ) (hp : |p| ≤ r) : (Φ (P p)).re=(Φ s).re+κ*p^2/2 := by
    have h := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc (hPoint p hp).1
    change Φ (P p)-Φ s=dysonSaddleHessian x u v*((p:ℂ)*c)^2/2 at h
    have hEq : dysonSaddleHessian x u v*((p:ℂ)*c)^2/2=((κ*p^2/2:ℝ):ℂ) := by
      calc
        _ = (dysonSaddleHessian x u v*c^2)*(p:ℂ)^2/2 := by ring
        _ = _ := by rw [hDirection];push_cast;ring
    rw [hEq] at h
    have hRe := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.ofReal_re] at hRe
    linarith only [hRe]
  have hP : DifferentiableOn ℝ P (Ioo (-r) r) := by
    intro p hp
    exact (hasDerivAt_dysonMorseRay_on_target x ht hv hMass hG hSrc c
      (hPoint p (abs_le.mpr ⟨hp.1.le,hp.2.le⟩)).1).differentiableAt.differentiableWithinAt
  have hNo (p : ℝ) (hp : p ∈ Ioo (-r) r) : P p ∉ U.path '' Icc a b := by
    rintro ⟨q,hq,he⟩
    have hQ := hRealPhase q hq
    change (Φ s).re+κ*r^2/2 ≤ (Φ (U.path q)).re at hQ
    rw [he,hCoreRe p (abs_le.mpr ⟨hp.1.le,hp.2.le⟩)] at hQ
    have hSq : p^2 < r^2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg p) hr.le).mpr (abs_lt.mpr hp)
    have hMul := mul_lt_mul_of_pos_left hSq hκ
    linarith only [hQ,hMul]
  have hEndSlit (p : ℝ) (hp : p ∈ Ioo (-r) r) : P p-U.path b ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hNormp := hNorm p (abs_le.mpr ⟨hp.1.le,hp.2.le⟩)
    have hRe := (Complex.abs_re_le_norm (P p-s)).trans hNormp
    rw [Complex.sub_re,stieltjesSpectralPoint_re] at hRe
    have hAbs := (abs_le.mp hRe).1
    have hpr : |p| < r := abs_lt.mpr hp
    change (P p).re-(U.path b).re > 0
    linarith only [hAbs,hRemote,hpr,hr]
  have hStartSlit (p : ℝ) (hp : p ∈ Ioo (-r) r) : P p-U.path a ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hpSmall : |p| ≤ v/1600 := (abs_le.mpr ⟨hp.1.le,hp.2.le⟩).trans (by linarith only [hrSmall,hv])
    have hrSmall' : |-r| ≤ v/1600 := by rw [abs_neg,abs_of_pos hr];linarith only [hrSmall,hv]
    have hGrowth := dysonMorse_inverse_ray_projected_growth x ht hv hMass hG hSrc hTarget c hc
      Complex.reCLM (fun z => Complex.abs_re_le_norm z) hcRe hrSmall' hpSmall hp.1.le
    change (p-(-r))/4 ≤ (P p).re-(P (-r)).re at hGrowth
    rw [hStart]
    change 0 < (P p).re-(P (-r)).re
    linarith only [hGrowth,hp.1]
  have hZero : P 0=s := by
    have hs : s ∈ G.source := by rw [hSrc];exact mem_ball_self (by positivity)
    have hC0 : G s=0 := by rw [hG];exact (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
    change G.symm ((0:ℂ)*c)=s
    rw [zero_mul,←hC0,G.left_inv hs]
  have hAtZero : nativeSimplePoleLogDefect U (P 0)=0 := by
    rw [hZero]
    apply nativeSimplePoleLogDefect_eq_zero_of_graph_right hab U γ hLeft
    change (γ.path s.im).re ≤ s.re
    rw [stieltjesSpectralPoint_im,hSaddle]
  intro p hp
  rw [nativeSimplePoleLogDefect_eq_along_curve hab U P hP hNo hEndSlit hStartSlit hp
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith only [hr],hr⟩),hAtZero]

theorem nativeSimplePoleLogDefect_conjugate_zero_of_nonneg_height
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hUpper : ∀ q ∈ Icc a b,0 ≤ (U.path q).im) {v : ℂ} (hv : 0 < v.im) :
    nativeSimplePoleLogDefect U.conjugate v=0 := by
  have hSlit (q : ℝ) (hq : q ∈ Icc a b) : (-1:ℂ)*(U.conjugate.path q-v) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    have hPos : 0 < (v-conj (U.path q)).im := by
      rw [Complex.sub_im,Complex.conj_im]
      linarith only [hv,hUpper q hq]
    have hEq : (-1:ℂ)*(U.conjugate.path q-v)=v-conj (U.path q) := by
      change (-1:ℂ)*(conj (U.path q)-v)=v-conj (U.path q)
      ring
    rw [hEq]
    exact hPos.ne'
  have hI := U.conjugate.integral_simplePole_of_slit hab v (-1) (by norm_num) hSlit
  have hEq (w : ℂ) : (-1:ℂ)*(w-v)=v-w := by ring
  simp only [hEq] at hI
  unfold nativeSimplePoleLogDefect
  rw [hI,sub_self]

theorem dysonMorse_left_far_arc_reflected_log_defect_zero_on_core {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) (hrSmall : r ≤ v/6400)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target) (c : ℂ)
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (γ : VerticalGraph) (hSaddle : γ.path v=stieltjesSpectralPoint u v)
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hLeft : ∀ q ∈ Icc a b,(U.path q).re < (γ.path (U.path q).im).re)
    (hUpper : ∀ q ∈ Icc a b,0 ≤ (U.path q).im)
    (hStart : U.path a=dysonMorseRay G c (-r))
    (hRemote : (U.path b).re < u-4*r)
    (hRealPhase : ∀ q ∈ Icc a b,
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re+
        ‖dysonSaddleHessian x u v‖*r^2/2 ≤
          (finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)).re) :
    ∀ p ∈ Ioo (-r) r,nativeReflectedSimplePoleLogDefect U (dysonMorseRay G c p)=0 := by
  have hOwn := dysonMorse_left_far_arc_log_defect_zero_on_core x ht hv hMass hr hrSmall G hG hSrc hTarget
    c hc hcRe hDirection γ hSaddle hab U hLeft hStart hRemote hRealPhase
  intro p hp
  have hcU : ‖c‖ ≤ (8/7:ℝ) := by rw [hc];norm_num
  have hP := (dysonMorseRay_point_data x hv G hG hSrc hTarget hcU hrSmall
    (abs_le.mpr ⟨hp.1.le,hp.2.le⟩)).2.1
  have hDist : ‖dysonMorseRay G c p-stieltjesSpectralPoint u v‖ < v/400 := by
      simpa only [dist_eq_norm, stieltjesSpectralPoint] using mem_ball.mp hP
  have hIm := Complex.abs_im_le_norm (dysonMorseRay G c p-stieltjesSpectralPoint u v)
  rw [Complex.sub_im,stieltjesSpectralPoint_im] at hIm
  have hPUpper : 0 < (dysonMorseRay G c p).im := by
    linarith only [hDist,(abs_le.mp (hIm.trans hDist.le)).1,hv]
  rw [nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference,hOwn p hp,
    nativeSimplePoleLogDefect_conjugate_zero_of_nonneg_height hab U hUpper hPUpper,sub_self]

end
end AggarwalHuang
