import AggarwalHuang.DysonSaddlePhaseTaylor
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Removing the quadratic zero of the Dyson phase at an arbitrary positive saddle
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

def dysonSaddlePhaseQuotient {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ) (w : ℂ) : ℂ :=
  let s := (u:ℂ)+(v:ℂ)*I
  let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
  (2:ℂ)*dslope (dslope P s) s w/dysonSaddleHessian x u v

theorem dysonSaddlePhaseQuotient_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    let H := dysonSaddleHessian x u v
    let Q := dysonSaddlePhaseQuotient x t u v
    DifferentiableOn ℂ Q (Metric.ball s (v/2)) ∧ Q s = 1 ∧
      (∀ w : ℂ, finiteDysonPhase t y x w-finiteDysonPhase t y x s = H*(w-s)^2*Q w/2) ∧
      ∀ w ∈ Metric.closedBall s (v/2), ‖Q w-1‖ ≤ 6/v*‖w-s‖ := by
  intro s y H Q
  let P := finiteDysonPhase t y x
  let J := dslope (dslope P s) s
  have hHp : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm H)
  have hH : H ≠ 0 := norm_pos_iff.mp hHp
  have hPos (w : ℂ) (hw : ‖w-s‖ ≤ v/2) : 0 < w.im := by
    have h := Complex.abs_im_le_norm (w-s)
    rw [Complex.sub_im,show s.im = v by simp [s]] at h
    have h' := (abs_le.mp h).1
    linarith only [h',hw,hv]
  have hDerivP (w : ℂ) (hw : ‖w-s‖ ≤ v/2) :=
    hasDerivAt_finiteDysonPhase x ht y w (fun i =>
      Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using (hPos w hw).ne')))
  have hDP : DifferentiableOn ℂ P (Metric.ball s (v/2)) := by
    intro w hw
    exact (hDerivP w (by simpa only [← dist_eq_norm] using (Metric.mem_ball.mp hw).le)).differentiableAt.differentiableWithinAt
  have hBall : Metric.ball s (v/2) ∈ 𝓝 s := Metric.ball_mem_nhds s (half_pos hv)
  have hDJ : DifferentiableOn ℂ J (Metric.ball s (v/2)) :=
    (differentiableOn_dslope hBall).mpr ((differentiableOn_dslope hBall).mpr hDP)
  have hDQ : DifferentiableOn ℂ Q (Metric.ball s (v/2)) := hDJ.const_mul (2:ℂ) |>.div_const H
  have hDZero : deriv P s = 0 := by
    have hFactor := dysonPhaseDeriv_eq_conj_pair x ht hv hMass s
      (fun i he => hv.ne' (by
        have hi := congrArg Complex.im he
        simpa only [s,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
          Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add] using hi))
    dsimp only at hFactor
    rw [(hDerivP s (by simp only [sub_self,norm_zero]; positivity)).deriv]
    simpa only [s,sub_self,zero_mul] using hFactor
  have hId (w : ℂ) : P w-P s = H*(w-s)^2*Q w/2 := by
    have h1 := sub_smul_dslope P s w
    have h2 := sub_smul_dslope (dslope P s) s w
    rw [dslope_same,hDZero,sub_zero] at h2
    simp only [smul_eq_mul] at h1 h2
    have he : (w-s)^2*J w = P w-P s := by
      dsimp only [J]
      rw [pow_two,mul_assoc,h2,h1]
    dsimp only [Q,dysonSaddlePhaseQuotient]
    change P w-P s = H*(w-s)^2*((2:ℂ)*J w/H)/2
    rw [← he]
    field_simp
  have hBoundOff (w : ℂ) (hw : ‖w-s‖ ≤ v/2) (hne : w ≠ s) :
      ‖Q w-1‖ ≤ 6/v*‖w-s‖ := by
    have hT := norm_finiteDysonPhase_sub_quadratic_le x ht hv hMass hw
    change ‖P w-P s-H*(w-s)^2/2‖ ≤ 3*‖H‖/v*‖w-s‖^3 at hT
    rw [hId w,show H*(w-s)^2*Q w/2-H*(w-s)^2/2 =
      (H*(w-s)^2/2)*(Q w-1) by ring,norm_mul,norm_div,norm_mul,norm_pow,
      Complex.norm_ofNat] at hT
    have hNormPos : 0 < ‖w-s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    apply (mul_le_mul_iff_right₀ (show 0 < ‖H‖*‖w-s‖^2/2 by positivity)).mp
    convert hT using 1
    ring
  have hCont : ContinuousAt Q s := (hDQ.differentiableAt hBall).continuousAt
  have hZero : Q s = 1 := by
    have hL : Tendsto (fun w : ℂ => ‖Q w-1‖) (𝓝[≠] s) (𝓝 ‖Q s-1‖) :=
      (hCont.sub continuousAt_const).norm.tendsto.mono_left nhdsWithin_le_nhds
    have hR : Tendsto (fun w : ℂ => 6/v*‖w-s‖) (𝓝[≠] s) (𝓝 0) := by
      have hh : ContinuousAt (fun w : ℂ => 6/v*‖w-s‖) s := by fun_prop
      simpa only [sub_self,norm_zero,mul_zero] using hh.tendsto.mono_left nhdsWithin_le_nhds
    have hLe : ‖Q s-1‖ ≤ 0 := le_of_tendsto_of_tendsto hL hR (by
      have hCloseBall : ∀ᶠ w : ℂ in 𝓝 s, w ∈ Metric.closedBall s (v/2) :=
        Metric.closedBall_mem_nhds s (half_pos hv)
      have hClose : ∀ᶠ w : ℂ in 𝓝[≠] s, ‖w-s‖ ≤ v/2 :=
        (hCloseBall.mono fun w hw => by simpa only [← dist_eq_norm] using Metric.mem_closedBall.mp hw).filter_mono nhdsWithin_le_nhds
      filter_upwards [hClose,self_mem_nhdsWithin] with w hw hne
      exact hBoundOff w hw hne)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hLe)
  refine ⟨hDQ,hZero,hId,?_⟩
  intro w hw
  rcases eq_or_ne w s with rfl | hne
  · simp only [hZero,sub_self,norm_zero,mul_zero,le_refl]
  · exact hBoundOff w (by simpa only [← dist_eq_norm] using Metric.mem_closedBall.mp hw) hne

end
end AggarwalHuang
