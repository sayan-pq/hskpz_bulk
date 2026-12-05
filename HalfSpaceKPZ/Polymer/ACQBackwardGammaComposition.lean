module

public import HalfSpaceKPZ.Polymer.ACQBackwardResidueKernel
public import HalfSpaceKPZ.Polymer.ACQInitialContourSplit
import HalfSpaceKPZ.Polymer.VerticalAnalyticEvaluation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Cauchy projection of the homogeneous Gamma pole -/

public section

open Complex MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem initialCircle_re_abs_le (t : ℝ) :
    |(circleMap (0:ℂ) (1/4) t).re| ≤ (1/4:ℝ) :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_circleMap_zero]; norm_num)

private theorem initialCircle_ne_zero (t : ℝ) : circleMap (0:ℂ) (1/4) t ≠ 0 := by
  intro h
  have hh := norm_circleMap_zero (1/4) t
  rw [h,norm_zero] at hh
  norm_num at hh

private theorem initialCircle_mellinFactor_continuousAt_ne_zero (d : ℕ) {γ : ℝ}
    (hγ : 3/2 ≤ γ) (r t : ℝ) :
    let v := circleMap (0:ℂ) (1/4) t
    let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
    ContinuousAt F v ∧ F v ≠ 0 := by
  intro v F
  have hv := abs_le.mp (initialCircle_re_abs_le t)
  have h₁ (j : Fin d) : v.re < (fun _ : Fin d ↦ γ) j := by dsimp [v] at *; linarith [hv.2]
  have h₂ (j : Fin d) : (fun _ : Fin d ↦ (0:ℝ)) j - 1 < v.re := by dsimp [v] at *; linarith [hv.1]
  exact ⟨(differentiableAt_logGammaMellinFactor_of_strip _ _ _ _ h₁ h₂).continuousAt,
    logGammaMellinFactor_ne_zero_of_strip _ _ _ _ h₁ h₂ (fun j ↦ by simpa only [v,Complex.ofReal_zero] using initialCircle_ne_zero t)⟩

private theorem continuous_backwardOppositePoint : Continuous backwardOppositePoint := by
  unfold backwardOppositePoint
  fun_prop

private theorem norm_inv_backwardOpposite_sub_circle_le (u t : ℝ) :
    ‖(backwardOppositePoint u-circleMap (0:ℂ) (1/4) t)⁻¹‖ ≤ 4 := by
  have h := Complex.abs_re_le_norm (backwardOppositePoint u-circleMap (0:ℂ) (1/4) t)
  rw [Complex.sub_re,backwardOppositePoint_re] at h
  have h' := (abs_le.mp (initialCircle_re_abs_le t)).2
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/4)
    ((show (1/4:ℝ) ≤ 1/2-(circleMap (0:ℂ) (1/4) t).re by linarith).trans
      ((le_abs_self _).trans h))).trans_eq (by norm_num)

private noncomputable def initialCircleAmplitude (d : ℕ) (γ r : ℝ) (u : ℝ) (v : ℂ) : ℂ :=
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  (Real.pi:ℂ) / Complex.sin ((Real.pi:ℂ)*(v-backwardOppositePoint u)) *
    F (backwardOppositePoint u) / F v

private theorem logGammaContourPair_eq_circleAmplitude (d : ℕ) (γ r u : ℝ) (q v : ℂ) :
    logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (backwardOppositePoint u) q v =
    initialCircleAmplitude d γ r u v * (q-v)⁻¹ := by
  simp only [logGammaContourPair,initialCircleAmplitude,div_eq_mul_inv,mul_inv]
  ring

private theorem continuous_initialCircleAmplitude (d : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ) (r : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ initialCircleAmplitude d γ r p.1 (circleMap (0:ℂ) (1/4) p.2)) := by
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  have hF₁ : Continuous (fun u : ℝ ↦ F (backwardOppositePoint u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (differentiableAt_logGammaMellinFactor_of_strip _ _ _ _
      (fun j : Fin d ↦ by rw [backwardOppositePoint_re]; linarith)
      (fun j : Fin d ↦ by rw [backwardOppositePoint_re]; norm_num)).continuousAt.comp'
      (f := backwardOppositePoint) continuous_backwardOppositePoint.continuousAt
  have hfc : Continuous (fun t : ℝ ↦ F (circleMap (0:ℂ) (1/4) t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (initialCircle_mellinFactor_continuousAt_ne_zero d hγ r t).1.comp'
      (f := circleMap 0 (1/4)) (continuous_circleMap 0 (1/4)).continuousAt
  have hw : Continuous (fun p : ℝ × ℝ ↦ backwardOppositePoint p.1) :=
    continuous_backwardOppositePoint.comp continuous_fst
  have hc : Continuous (fun p : ℝ × ℝ ↦ circleMap (0:ℂ) (1/4) p.2) :=
    (continuous_circleMap 0 (1/4)).comp continuous_snd
  have hS : Continuous (fun p : ℝ × ℝ ↦
      Complex.sin ((Real.pi:ℂ)*(circleMap (0:ℂ) (1/4) p.2-backwardOppositePoint p.1))) :=
    Complex.continuous_sin.comp (continuous_const.mul (hc.sub hw))
  unfold initialCircleAmplitude
  apply ((continuous_const.div hS ?_).mul (hF₁.comp continuous_fst)).div (hfc.comp continuous_snd)
    (fun p ↦ (initialCircle_mellinFactor_continuousAt_ne_zero d hγ r p.2).2)
  intro p
  have hV := abs_le.mp (initialCircle_re_abs_le p.2)
  have hRe : (circleMap (0:ℂ) (1/4) p.2 - backwardOppositePoint p.1).re < 0 := by
    rw [Complex.sub_re,backwardOppositePoint_re]
    linarith [hV.2]
  refine complex_sin_pi_mul_ne_zero_of_strip ?_ (hRe.trans zero_lt_one) ?_
  · rw [Complex.sub_re,backwardOppositePoint_re]
    linarith [hV.1]
  · intro e
    rw [e,Complex.zero_re] at hRe
    exact (lt_irrefl _ hRe)

theorem initialHomogeneousSplitKernel_eq_circle (n : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ)
    (r t' t : ℝ) :
    initialHomogeneousSplitKernel n γ r t' t =
      (2*(Real.pi:ℂ))⁻¹^2 * I⁻¹ *
        (∮ v in C(0,1/4), logGammaContourPair (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r
          (backwardOppositePoint t) (backwardOppositePoint t') v) := by
  rw [circleIntegral_homogeneousPair_eq_initial_vertical_sub n hγ r _ _
    (backwardOppositePoint_re _) (backwardOppositePoint_re _)]
  unfold initialHomogeneousSplitKernel backwardOppositePoint
  push_cast
  rw [← mul_assoc _ I _,mul_assoc ((2*(Real.pi:ℂ))⁻¹^2) I⁻¹ I,
    inv_mul_cancel₀ Complex.I_ne_zero,mul_one]

theorem continuous_initialHomogeneousSplitKernel_of_circle (n : ℕ) {γ : ℝ}
    (hγ : 3/2 ≤ γ) (r : ℝ) :
    Continuous (Function.uncurry (initialHomogeneousSplitKernel n γ r)) := by
  simp_rw [Function.uncurry_def, initialHomogeneousSplitKernel_eq_circle n hγ r]
  apply continuous_const.mul
  unfold circleIntegral
  simp only [deriv_circleMap,smul_eq_mul,logGammaContourPair_eq_circleAmplitude]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hA := (continuous_initialCircleAmplitude (n+1) hγ r).comp
    (continuous_fst.snd.prodMk continuous_snd :
      Continuous (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.2,p.2)))
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ circleMap (0:ℂ) (1/4) p.2) :=
    (continuous_circleMap 0 (1/4)).comp continuous_snd
  have hw : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ backwardOppositePoint p.1.1) :=
    continuous_backwardOppositePoint.comp continuous_fst.fst
  exact (hc.mul continuous_const).mul (hA.mul ((hw.sub hc).inv₀ fun p e ↦ by
    change backwardOppositePoint p.1.1 - circleMap (0:ℂ) (1/4) p.2 = 0 at e
    have he := congrArg Complex.re (sub_eq_zero.mp e)
    rw [backwardOppositePoint_re] at he
    linarith [(abs_le.mp (initialCircle_re_abs_le p.2)).2]))


/-- The residue at the translated Gamma pole is exactly the composition
of its corresponding sine residue with the original circle kernel. -/
theorem integral_backwardSineResidueKernel_mul_initialSplit (n m : ℕ) (hm : 0 < m)
    {γ : ℝ} (hγ : 3/2 ≤ γ) (r t' t : ℝ) :
    (∫ y : ℝ, backwardSineResidueKernel (n+1) m γ r t' y *
      initialHomogeneousSplitKernel n γ r y t) =
    (-1:ℂ)^m * (2*(Real.pi:ℂ))⁻¹^2 * I⁻¹ *
      (∮ v in C(0,1/4), backwardMellinRatio (n+1) m γ r v *
        logGammaContourPair (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r
          (backwardOppositePoint t) (backwardOppositePoint t'+(m:ℂ)) v) := by
  let R := backwardMellinRatio (n+1) m γ r
  let μ : Measure ℝ := volume.restrict (Icc 0 (2*Real.pi))
  let w := backwardOppositePoint
  let c := circleMap (0:ℂ) (1/4)
  let q := w t'+(m:ℂ)
  let A (θ : ℝ) := initialCircleAmplitude (n+1) γ r t (c θ) * (c θ*I)
  let D (y : ℝ) := R (w y)*(q-w y)⁻¹
  let K (p : ℝ × ℝ) := D p.1*A p.2*(w p.1-c p.2)⁻¹
  let u := (2*(Real.pi:ℂ))⁻¹
  have hR : Integrable (fun y : ℝ ↦ R (w y)) :=
    integrable_backwardMellinRatio (n+1) m (by omega) hm (by linarith)
  have hA : Continuous A := by
    unfold A
    exact ((continuous_initialCircleAmplitude (n+1) hγ r).comp
      (continuous_const.prodMk continuous_id)).mul ((continuous_circleMap _ _).mul continuous_const)
  have hc : Continuous c := continuous_circleMap _ _
  have hq : (1/2:ℝ) < q.re := by
    simp only [q,w,add_re,backwardOppositePoint_re,natCast_re]
    linarith [show (0:ℝ) < (m:ℝ) from Nat.cast_pos.mpr hm]
  have hQc (y : ℝ) : q-w y ≠ 0 := by
    intro e
    have he := congrArg Complex.re (sub_eq_zero.mp e)
    rw [show (w y).re=1/2 from backwardOppositePoint_re y] at he
    exact hq.ne he.symm
  have hD : Continuous D := by
    have hRR : Continuous (fun y ↦ R (w y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have h₁ : (w y).re < 1 := by unfold w; rw [backwardOppositePoint_re]; norm_num
      have h₂ : (w y).re < γ := by unfold w; rw [backwardOppositePoint_re]; linarith
      exact (analyticAt_backwardMellinRatio (n+1) m γ r h₁ h₂).continuousAt.comp'
        (f := w) continuous_backwardOppositePoint.continuousAt
    exact hRR.mul ((continuous_const.sub continuous_backwardOppositePoint).inv₀ hQc)
  have hNe (y θ : ℝ) : w y-c θ ≠ 0 := by
    intro e
    have he := congrArg Complex.re (sub_eq_zero.mp e)
    rw [show (w y).re=1/2 from backwardOppositePoint_re y] at he
    linarith [(abs_le.mp (initialCircle_re_abs_le θ)).2]
  have hDNorm (y : ℝ) : ‖D y‖ ≤ ‖R (w y)‖*(m:ℝ)⁻¹ := by
    rw [show D y=R (w y)*(q-w y)⁻¹ from rfl,norm_mul,norm_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Nat.cast_pos.mpr hm)
      (by convert norm_backwardSineResidueKernel_denominator_ge m t' y using 2
          unfold q w
          ring)) (norm_nonneg _)
  have hAI : Integrable A μ :=
    hA.continuousOn.integrableOn_compact isCompact_Icc
  have hDom :
      Integrable (fun p : ℝ × ℝ ↦ (‖R (w p.1)‖*(m:ℝ)⁻¹*4)*‖A p.2‖)
        (volume.prod μ) :=
    ((hR.norm.mul_const _).mul_const _).mul_prod hAI.norm
  have hK : Integrable K (volume.prod μ) := by
    have hW : Continuous (fun p : ℝ × ℝ ↦ w p.1) :=
      continuous_backwardOppositePoint.comp continuous_fst
    have hC : Continuous (fun p : ℝ × ℝ ↦ c p.2) := hc.comp continuous_snd
    have hCont : Continuous K := by
      unfold K
      exact ((hD.comp continuous_fst).mul (hA.comp continuous_snd)).mul
        ((hW.sub hC).inv₀ (fun p ↦ hNe p.1 p.2))
    refine hDom.mono' hCont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    unfold K
    simp only [norm_mul]
    calc
      _ ≤ (‖R (w p.1)‖*(m:ℝ)⁻¹*‖A p.2‖)*4 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hDNorm _) (norm_nonneg _))
          (norm_inv_backwardOpposite_sub_circle_le _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hFubini : (∫ y : ℝ, (∫ θ, K (y,θ) ∂μ) ∂volume) = ∫ θ, (∫ y : ℝ, K (y,θ) ∂volume) ∂μ := by
    exact integral_integral_swap (f := fun y θ ↦ K (y,θ)) hK
  have hProj (θ : ℝ) :
      (∫ y : ℝ, K (y,θ)) =
        (2*(Real.pi:ℂ)) * (R (c θ)*A θ*(q-c θ)⁻¹) := by
    let B := |r|^m*(((1-(1/2:ℝ))⁻¹*(γ-1/2)⁻¹)^(n+1))^m
    have hB : 0 ≤ B := by
      unfold B
      have : 0 ≤ γ-1/2 := by linarith
      have : 0 ≤ 1-(1/2:ℝ) := by norm_num
      positivity
    have hc' : (c θ).re < (1/2:ℝ) := by
      have h := (abs_le.mp (initialCircle_re_abs_le θ)).2
      unfold c
      linarith
    have hp := integral_leftCauchyProjection_eval (g := R) (M := B) hc' hq hB
      (fun z hz ↦ analyticAt_backwardMellinRatio (n+1) m γ r (by linarith) (by linarith))
      (fun z hz ↦ norm_backwardMellinRatio_le_of_re_le (n+1) m (by norm_num) (by linarith) hz)
    have e (y : ℝ) : K (y,θ) = A θ*(R (w y)*((q-w y)⁻¹*(w y-c θ)⁻¹)) := by
      unfold K D
      ring
    simp_rw [e,integral_const_mul]
    have hp' : (∫ y : ℝ, R (w y) * ((q-w y)⁻¹*(w y-c θ)⁻¹)) =
        ((2*Real.pi:ℝ):ℂ)*R (c θ)*(q-c θ)⁻¹ := by simpa [w,backwardOppositePoint] using hp
    rw [hp']
    push_cast
    ring
  have hStart (y : ℝ) : backwardSineResidueKernel (n+1) m γ r t' y *
      initialHomogeneousSplitKernel n γ r y t = (u*(-1:ℂ)^m*(u^2*I⁻¹)) *
        (∫ θ, K (y,θ) ∂μ) := by
    rw [initialHomogeneousSplitKernel_eq_circle n hγ r]
    rw [circleIntegral_def_Icc]
    simp only [logGammaContourPair_eq_circleAmplitude,deriv_circleMap,smul_eq_mul]
    have he (θ : ℝ) : K (y,θ) = D y *
        ((c θ*I)*(initialCircleAmplitude (n+1) γ r t (c θ)*(w y-c θ)⁻¹)) := by
      unfold K A
      ring
    simp_rw [he,integral_const_mul]
    change backwardSineResidueKernel (n+1) m γ r t' y * (u^2*I⁻¹ *
      (∫ θ, (c θ*I)*(initialCircleAmplitude (n+1) γ r t (c θ)*(w y-c θ)⁻¹) ∂μ)) = _
    unfold backwardSineResidueKernel D q w R u
    simp only [div_eq_mul_inv]
    ring
  have hFinish :
      (∮ v in C(0,1/4), R v*logGammaContourPair (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r (w t) q v) =
      ∫ θ, R (c θ)*A θ*(q-c θ)⁻¹ ∂μ := by
    rw [circleIntegral_def_Icc]
    apply integral_congr_ae
    exact ae_of_all _ fun θ ↦ by
      simp only [deriv_circleMap,smul_eq_mul]
      rw [show w t = backwardOppositePoint t from rfl,logGammaContourPair_eq_circleAmplitude]
      unfold A c
      ring
  change (∫ y : ℝ, backwardSineResidueKernel (n+1) m γ r t' y *
    initialHomogeneousSplitKernel n γ r y t) =
    (-1:ℂ)^m*u^2*I⁻¹*(∮ v in C(0,1/4), R v*
      logGammaContourPair (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r (w t) q v)
  simp_rw [hStart]
  rw [integral_const_mul,hFubini,hFinish]
  have hi : (∫ θ, (∫ y : ℝ, K (y,θ)) ∂μ) =
      ∫ θ, (2*(Real.pi:ℂ))*(R (c θ)*A θ*(q-c θ)⁻¹) ∂μ :=
    integral_congr_ae (ae_of_all _ hProj)
  rw [hi,integral_const_mul]
  have hu : u*(2*(Real.pi:ℂ)) = 1 := inv_mul_cancel₀
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  linear_combination ((-1:ℂ)^m*u^2*I⁻¹*(∫ θ, R (c θ)*A θ*(q-c θ)⁻¹ ∂μ))*hu

end HalfSpaceKPZ.Polymer
