import AggarwalHuang.AiryVerticalLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Airy kernel as a vertical-line and ray integral
-/

namespace AggarwalHuang

open Complex Function MeasureTheory Set SixVertexJams.Airy
open scoped ComplexConjugate

noncomputable section

private theorem airyEntire_shift (x r : ℝ) (z : ℂ) :
    airyEntire (x+r) z = airyEntire x z*Complex.exp (-(r:ℂ)*z) := by
  rw [airyEntire,airyEntire,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integral_airyRay_conjugate_integrable (y : ℝ) :
    IntegrableOn (fun s : ℝ => (conj airyUpperRaySlope) *
      airyEntire y ((conj airyUpperRaySlope)*(s:ℂ))) (Ioi 0) := by
  have h := (integrableOn_airyEntire_upperRay y).const_mul airyUpperRaySlope
  let f (s : ℝ) := (conj airyUpperRaySlope)*airyEntire y ((conj airyUpperRaySlope)*(s:ℂ))
  have hC : Continuous f := by
    have hE : Continuous (airyEntire y) := (differentiable_airyEntire y).continuous
    unfold f
    fun_prop
  have hNorm (s : ℝ) : ‖f s‖ = ‖airyUpperRaySlope*airyEntire y (airyUpperRaySlope*(s:ℂ))‖ := by
    have hF : f s = conj (airyUpperRaySlope*airyEntire y (airyUpperRaySlope*(s:ℂ))) := by
      simp only [f,map_mul,← airyEntire_conj,conj_ofReal]
    rw [hF,norm_conj]
  exact h.norm.mono' hC.aestronglyMeasurable (ae_of_all _ fun s => (hNorm s).le)

private theorem integrable_airyRayLaplace_prod (x : ℝ) {B w : ℂ}
    (hB : 0 ≤ B.re) (hw : 0 < w.re)
    (hRay : IntegrableOn (fun s : ℝ => B*airyEntire x (B*(s:ℂ))) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ => (B*airyEntire x (B*(p.1:ℂ)))*
        Complex.exp (-(w+B*(p.1:ℂ))*(p.2:ℂ)))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f (s : ℝ) := B*airyEntire x (B*(s:ℂ))
  let g (r : ℝ) := Real.exp (-w.re*r)
  let H (p : ℝ × ℝ) := f p.1*Complex.exp (-(w+B*(p.1:ℂ))*(p.2:ℂ))
  have hf : Integrable f μ := hRay
  have hg : Integrable g μ := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0
  have hC : Continuous H := by
    have hE : Continuous (airyEntire x) := (differentiable_airyEntire x).continuous
    unfold H f
    fun_prop
  have hG : Continuous (fun p : ℝ × ℝ => ‖f p.1‖*g p.2) := by
    have hE : Continuous (airyEntire x) := (differentiable_airyEntire x).continuous
    unfold f g
    fun_prop
  change Integrable H (μ.prod μ)
  apply (hf.norm.mul_prod hg).mono' hC.aestronglyMeasurable
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hC.norm.measurable hG.measurable)]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  change ‖H (s,r)‖ ≤ ‖f s‖*g r
  simp only [H,norm_mul,Complex.norm_exp,g]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  simp only [Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,neg_mul]
  nlinarith only [mul_nonneg (mul_nonneg hB hs.le) hr.le]

private theorem integral_airyRayResolvent_eq_laplace (x : ℝ) {B w : ℂ}
    (hB : 0 ≤ B.re) (hw : 0 < w.re)
    (hRay : IntegrableOn (fun s : ℝ => B*airyEntire x (B*(s:ℂ))) (Ioi 0)) :
    (∫ s in Ioi (0:ℝ), B*airyEntire x (B*(s:ℂ))/(w+B*(s:ℂ))) =
      ∫ r in Ioi (0:ℝ), Complex.exp (-w*(r:ℂ))*
        (∫ s in Ioi (0:ℝ), B*airyEntire (x+r) (B*(s:ℂ))) := by
  let H (s r : ℝ) := B*airyEntire x (B*(s:ℂ))*Complex.exp (-(w+B*(s:ℂ))*(r:ℂ))
  have hI := integrable_airyRayLaplace_prod x hB hw hRay
  calc
    _ = ∫ s in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), H s r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hPos : 0 < (w+B*(s:ℂ)).re := by
        simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
        exact add_pos_of_pos_of_nonneg hw (mul_nonneg hB hs.le)
      have hNeg : (-(w+B*(s:ℂ))).re < 0 := by rw [Complex.neg_re]; exact neg_lt_zero.mpr hPos
      have hDen : (∫ r in Ioi (0:ℝ), Complex.exp (-(w+B*(s:ℂ))*(r:ℂ))) =
          (w+B*(s:ℂ))⁻¹ := by
        rw [integral_exp_mul_complex_Ioi hNeg 0]
        simp only [ofReal_zero,mul_zero,Complex.exp_zero,div_neg,← neg_div,neg_neg,one_div]
      dsimp only
      unfold H
      rw [integral_const_mul,hDen,div_eq_mul_inv]
    _ = ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), H s r := integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun s => by
          have hE : -(w+B*(s:ℂ))*(r:ℂ) = -w*(r:ℂ)+(-(r:ℂ))*(B*(s:ℂ)) := by ring
          dsimp only [H]
          rw [hE,Complex.exp_add,airyEntire_shift]
          ring

theorem integral_airyRaysResolvent_eq_laplace (x : ℝ) {w : ℂ} (hw : 0 < w.re) :
    (∫ s in Ioi (0:ℝ), airyUpperRaySlope*airyEntire x (airyUpperRaySlope*(s:ℂ))/
        (w+airyUpperRaySlope*(s:ℂ))) -
      (∫ s in Ioi (0:ℝ), (conj airyUpperRaySlope)*airyEntire x ((conj airyUpperRaySlope)*(s:ℂ))/
        (w+(conj airyUpperRaySlope)*(s:ℂ))) =
      (2*Real.pi*I:ℂ)*∫ r in Ioi (0:ℝ), Complex.exp (-w*(r:ℂ))*(ai (x+r):ℂ) := by
  have hRe : airyUpperRaySlope.re = 1 := by simp [airyUpperRaySlope,Complex.add_re,Complex.mul_re]
  have hU : 0 ≤ airyUpperRaySlope.re := hRe.symm ▸ zero_le_one
  have hD : 0 ≤ (conj airyUpperRaySlope).re := by simpa only [conj_re] using hU
  have hRU := (integrableOn_airyEntire_upperRay x).const_mul airyUpperRaySlope
  have hRD := integral_airyRay_conjugate_integrable x
  rw [integral_airyRayResolvent_eq_laplace x hU hw hRU,
    integral_airyRayResolvent_eq_laplace x hD hw hRD]
  have hIntegrable {B : ℂ} (hB : 0 ≤ B.re)
      (hRay : IntegrableOn (fun s : ℝ => B*airyEntire x (B*(s:ℂ))) (Ioi 0)) :
      IntegrableOn (fun r : ℝ => Complex.exp (-w*(r:ℂ))*
        (∫ s in Ioi (0:ℝ), B*airyEntire (x+r) (B*(s:ℂ)))) (Ioi 0) := by
    have h := (integrable_airyRayLaplace_prod x hB hw hRay).integral_prod_right
    refine h.congr (ae_of_all _ fun r => ?_)
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      dsimp only
      have hE : -(w+B*(s:ℂ))*(r:ℂ) = -w*(r:ℂ)+(-(r:ℂ))*(B*(s:ℂ)) := by ring
      rw [hE,Complex.exp_add,airyEntire_shift]
      ring
  rw [← integral_sub (hIntegrable hU hRU) (hIntegrable hD hRD),← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    dsimp only
    rw [← mul_sub,integral_airyRays_eq_ai]
    ring

def airyResolventRay (B : ℂ) (y : ℝ) (w : ℂ) : ℂ :=
  ∫ s in Ioi (0:ℝ), B*airyEntire y (B*(s:ℂ))/(w+B*(s:ℂ))

theorem integral_vertical_airyResolventRays_eq_kernel {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    (∫ v : ℝ, airyVertical x c v *
      (airyResolventRay airyUpperRaySlope y ((c:ℂ)+(v:ℂ)*I)-
        airyResolventRay (conj airyUpperRaySlope) y ((c:ℂ)+(v:ℂ)*I))) =
      (2*Real.pi*I:ℂ)*(2*Real.pi:ℝ)*(extendedKernel 0 x 0 y:ℂ) := by
  let w (v : ℝ) : ℂ := (c:ℂ)+(v:ℂ)*I
  have hW (v : ℝ) : (w v).re = c := by simp [w,Complex.add_re,Complex.mul_re]
  let F (v r : ℝ) := airyVertical x c v*Complex.exp (-(w v)*(r:ℂ))*(ai (y+r):ℂ)
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  obtain ⟨B,hB,hAi⟩ := exists_ai_exp_bound (c := 1) one_pos
  let g (r : ℝ) := (B*Real.exp (-y))*Real.exp (-c*r)
  have hf := integrable_airyVertical x hc
  have hg : Integrable g μ := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _
  have hFW : Measurable (uncurry F) := by
    have hfC : Continuous (airyVertical x c) := by unfold airyVertical airyEntire; fun_prop
    have hwC : Continuous w := by unfold w; fun_prop
    have hV : Measurable (fun p : ℝ × ℝ => airyVertical x c p.1*Complex.exp (-(w p.1)*(p.2:ℂ))) :=
      (show Continuous _ by fun_prop).measurable
    exact hV.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_ai.comp (measurable_const.add measurable_snd)))
  have hG : Measurable (fun p : ℝ × ℝ => ‖airyVertical x c p.1‖*g p.2) := by
    have hfC : Continuous (airyVertical x c) := by unfold airyVertical airyEntire; fun_prop
    unfold g
    exact (show Continuous _ by fun_prop).measurable
  have hI : Integrable (uncurry F) ((volume : Measure ℝ).prod μ) := by
    apply (hf.norm.mul_prod hg).mono' hFW.aestronglyMeasurable
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hFW.norm hG)]
    filter_upwards with v
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    have hAi' : |ai (y+r)| ≤ B*Real.exp (-y) := by
      refine (hAi (y+r)).trans ?_
      have hr₀ : 0 ≤ r := (show 0 < r from hr).le
      have hExponent : -(1:ℝ)*(y+r) ≤ -y := by linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) hB
    have hReExp : (-(w v)*(r:ℂ)).re = -c*r := by
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
        sub_zero,hW]
    change ‖F v r‖ ≤ ‖airyVertical x c v‖*g r
    simp only [F,norm_mul,Complex.norm_exp,hReExp,Complex.norm_real,Real.norm_eq_abs]
    dsimp only [g]
    rw [mul_assoc,mul_comm (Real.exp (-c*r)) _]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAi' (Real.exp_nonneg _)) (norm_nonneg _)
  have hWc (v : ℝ) : 0 < (w v).re := by rw [hW]; exact hc
  have hLap (v : ℝ) : airyResolventRay airyUpperRaySlope y (w v)-
      airyResolventRay (conj airyUpperRaySlope) y (w v) =
      (2*Real.pi*I:ℂ)*∫ r in Ioi (0:ℝ), Complex.exp (-(w v)*(r:ℂ))*(ai (y+r):ℂ) :=
    integral_airyRaysResolvent_eq_laplace y (hWc v)
  let K := (2*Real.pi*I:ℂ)
  change (∫ v : ℝ, airyVertical x c v * (airyResolventRay airyUpperRaySlope y (w v)-
    airyResolventRay (conj airyUpperRaySlope) y (w v))) =
    K*(2*Real.pi:ℝ)*(extendedKernel 0 x 0 y:ℂ)
  calc
    _ = K*∫ v : ℝ, ∫ r in Ioi (0:ℝ), F v r := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun v => by
        dsimp only
        rw [hLap]
        change airyVertical x c v * (K*∫ r in Ioi (0:ℝ), Complex.exp (-(w v)*(r:ℂ))*(ai (y+r):ℂ)) =
          K*∫ r in Ioi (0:ℝ), F v r
        rw [mul_left_comm (airyVertical x c v) K]
        congr 1
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun r => by dsimp [F]; ring
    _ = K*∫ r in Ioi (0:ℝ), ∫ v : ℝ, F v r := by
      rw [integral_integral_swap hI]
    _ = K*∫ r in Ioi (0:ℝ), ((2*Real.pi*ai (x+r):ℝ):ℂ)*(ai (y+r):ℂ) := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        have hE (v : ℝ) : airyVertical x c v*Complex.exp (-(w v)*(r:ℂ)) = airyVertical (x+r) c v := by
          unfold airyVertical
          rw [airyEntire_shift]
          congr 2
          dsimp [w]
          ring
        dsimp only [F]
        simp_rw [hE,integral_mul_const,integral_airyVertical_eq_ai _ hc]
    _ = _ := by
      have hE (r : ℝ) : ((2*Real.pi*ai (x+r):ℝ):ℂ)*(ai (y+r):ℂ) =
          (2*Real.pi:ℝ)*((ai (x+r)*ai (y+r):ℝ):ℂ) := by push_cast; ring
      simp_rw [hE,integral_const_mul,integral_complex_ofReal]
      simp only [extendedKernel,le_refl,if_true,sub_self,mul_zero,Real.exp_zero,one_mul,mul_assoc]

end

end AggarwalHuang
