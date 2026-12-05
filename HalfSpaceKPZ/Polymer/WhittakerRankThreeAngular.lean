module

public import HalfSpaceKPZ.Polymer.WhittakerBoundaryBetaProduct
import Mathlib.MeasureTheory.Integral.Prod

/-! # The angular beta factors of the width-three right boundary -/

noncomputable section

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem integral_unitInterval_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ x in Ioo (0:ℝ) 1, f (1-x)) = ∫ x in Ioo (0:ℝ) 1, f x := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) f 1
  simpa only [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] using h

private theorem betaDensity_reflect (a b : ℂ) (x : ℝ) :
    whittakerBetaDensity a b (1-x) = whittakerBetaDensity b a x := by
  unfold whittakerBetaDensity
  rw [sub_sub_cancel,add_comm]

private theorem integrableOn_betaDensity_comp_weight {a b p : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun k ↦ whittakerBetaDensity a b k*Complex.exp (-p*(log (1-w*(1-k)):ℂ))) (Ioo (0:ℝ) 1) := by
  let f (k : ℝ) := Complex.exp (-p*(log (1-w*(1-k)):ℂ))
  let C := exp (|p.re| * |log (1-w)|)
  have mf : Measurable f := by unfold f; fun_prop
  have mB : Measurable (whittakerBetaDensity a b) := by unfold whittakerBetaDensity; fun_prop
  change Integrable (fun k ↦ whittakerBetaDensity a b k*f k) ((volume : Measure ℝ).restrict (Ioo (0:ℝ) 1))
  refine ((integrableOn_whittakerBetaDensity ha hb).norm.mul_const C).mono'
    (mB.mul mf).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun k hk ↦ ?_)
  rw [norm_mul]
  have hv : 1-w < 1-w*(1-k) := by nlinarith [mul_pos hw.1 hk.1]
  have hv1 : 1-w*(1-k) ≤ 1 := by nlinarith [mul_nonneg hw.1.le (sub_nonneg.mpr hk.2.le)]
  have hs : 0 < 1-w := sub_pos.mpr hw.2
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold f C
  simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  apply exp_le_exp.mpr
  calc
    -p.re * log (1-w*(1-k)) ≤ |(-p.re)*log (1-w*(1-k))| := le_abs_self _
    _ = |p.re| * |log (1-w*(1-k))| := by rw [abs_mul,abs_neg]
    _ ≤ |p.re| * |log (1-w)| := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_nonpos (log_nonpos (hs.le.trans hv.le) hv1),
        abs_of_nonpos (log_nonpos hs.le (by linarith [hw.1]))]
      exact neg_le_neg (log_le_log hs hv.le)

/-- Two successive beta products evaluate the angular integral that
remains when the radial variable has been integrated in width three. -/
theorem integral_whittakerRankThreeAngular (a b c d e p : ℂ)
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (he : 0 < e.re)
    (hShape : b+c = d+e) (hTail : 0 < (e+a-p).re) :
    (∫ w in Ioo (0:ℝ) 1, ∫ t in Ioo (0:ℝ) 1, ∫ v in Ioo (0:ℝ) 1,
      whittakerBetaDensity d e w*whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*
        Complex.exp (-p*(log (1-w*(1-t*v)):ℂ))) =
      Complex.betaIntegral b c * Complex.betaIntegral e a * Complex.betaIntegral d (e+a-p) := by
  let I := Ioo (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let F (k : ℝ) := Complex.exp (-p*(log (1-k):ℂ))
  let B := Complex.betaIntegral b c
  let C := Complex.betaIntegral e a
  have mF : Measurable F := by unfold F; fun_prop
  have hTailWeight (k : ℝ) : whittakerBetaDensity d (e+a) k*F k = whittakerBetaDensity d (e+a-p) k := by
    unfold F whittakerBetaDensity
    rw [← Complex.exp_add]
    congr 1
    ring
  have hTailInt : IntegrableOn (fun k ↦ whittakerBetaDensity d (e+a) k*F k) I := by
    simp_rw [hTailWeight]
    exact integrableOn_whittakerBetaDensity hd hTail
  have hSecond := whittakerBetaDensity_product d e a mF he ha hTailInt
  have hFirst (w : ℝ) (hw : w ∈ I) :
      (∫ t : ℝ, ∫ v : ℝ,
        whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*F (w*(1-t*v)) ∂μ ∂μ) =
      B*(∫ k : ℝ, whittakerBetaDensity (d+e) a k*F (w*k) ∂μ) := by
    have m : Measurable (fun k : ℝ ↦ F (w*(1-k))) := mF.comp (by fun_prop)
    have hbc : 0 < (b+c).re := by rw [Complex.add_re]; exact add_pos hb hc
    have hI := integrableOn_betaDensity_comp_weight (p := p) ha hbc hw
    have h := integral_whittakerBetaDensity_product a b c m hb hc hI
    change _ = B*(∫ k in Ioo (0:ℝ) 1, whittakerBetaDensity (d+e) a k*F (w*k))
    rw [h,← integral_unitInterval_reflect]
    have hK (k : ℝ) : whittakerBetaDensity a (b+c) (1-k)*F (w*(1-(1-k))) =
        whittakerBetaDensity (d+e) a k*F (w*k) := by
      rw [betaDensity_reflect,hShape,sub_sub_cancel]
    simp_rw [hK]
    rfl
  have hPoint (w t v : ℝ) : whittakerBetaDensity d e w*whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*
      F (w*(1-t*v)) = whittakerBetaDensity d e w*(whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*
      F (w*(1-t*v))) := by ring
  change (∫ w : ℝ, ∫ t : ℝ, ∫ v : ℝ,
    whittakerBetaDensity d e w*whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*
      F (w*(1-t*v)) ∂μ ∂μ ∂μ) = B*C*Complex.betaIntegral d (e+a-p)
  simp_rw [hPoint,integral_const_mul]
  have hOuter :
      (∫ w : ℝ, whittakerBetaDensity d e w*(∫ t : ℝ, ∫ v : ℝ,
        whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*F (w*(1-t*v)) ∂μ ∂μ) ∂μ) =
      B*(∫ w : ℝ, ∫ k : ℝ, whittakerBetaDensity (d+e) a k*whittakerBetaDensity d e w*F (k*w) ∂μ ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun w hw ↦ ?_
    change whittakerBetaDensity d e w*(∫ t : ℝ, ∫ v : ℝ,
      whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*F (w*(1-t*v)) ∂μ ∂μ) = _
    rw [hFirst w hw]
    have hSwap (k : ℝ) : whittakerBetaDensity (d+e) a k*whittakerBetaDensity d e w*F (k*w) =
        whittakerBetaDensity d e w*(whittakerBetaDensity (d+e) a k*F (w*k)) := by rw [mul_comm k w]; ring
    simp_rw [hSwap,integral_const_mul]
    ring
  rw [hOuter]
  rw [integral_integral_swap (f := fun k w ↦ whittakerBetaDensity (d+e) a k*
    whittakerBetaDensity d e w*F (k*w)) hSecond.1 |>.symm]
  rw [hSecond.2]
  simp_rw [hTailWeight,integral_whittakerBetaDensity]
  ring

/-- The same angular evaluation in the coordinates obtained before the
two complemented beta variables are reflected. -/
theorem integral_whittakerRankThreeAngular_complements (a b c d e p : ℂ)
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (he : 0 < e.re)
    (hShape : b+c = d+e) (hTail : 0 < (e+a-p).re)
    (hI : let μ := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
      Integrable (fun q : ℝ × (ℝ × ℝ) ↦ whittakerBetaDensity c (a+b) q.1*
        whittakerBetaDensity d e q.2.1*whittakerBetaDensity b a q.2.2*
          Complex.exp (-p*(log (1-q.2.1+q.2.1*(1-q.2.2)*(1-q.1)):ℂ))) (μ.prod (μ.prod μ))) :
    (∫ v in Ioo (0:ℝ) 1, ∫ w in Ioo (0:ℝ) 1, ∫ u in Ioo (0:ℝ) 1,
      whittakerBetaDensity c (a+b) v*whittakerBetaDensity d e w*whittakerBetaDensity b a u*
        Complex.exp (-p*(log (1-w+w*(1-u)*(1-v)):ℂ))) =
      Complex.betaIntegral b c * Complex.betaIntegral e a * Complex.betaIntegral d (e+a-p) := by
  let I := Ioo (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let F (v w u : ℝ) := whittakerBetaDensity c (a+b) v*whittakerBetaDensity d e w*whittakerBetaDensity b a u*
    Complex.exp (-p*(log (1-w+w*(1-u)*(1-v)):ℂ))
  have hAssoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ))
      ((μ.prod μ).prod μ) (μ.prod (μ.prod μ)) := measurePreserving_prodAssoc _ _ _
  have hJ : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) ((μ.prod μ).prod μ) :=
    hAssoc.integrable_comp_of_integrable hI
  have hG : Integrable (fun q : ℝ × ℝ ↦ ∫ u : ℝ, F q.1 q.2 u ∂μ) (μ.prod μ) := hJ.integral_prod_left
  change (∫ v : ℝ, ∫ w : ℝ, ∫ u : ℝ, F v w u ∂μ ∂μ ∂μ) = _
  rw [integral_integral_swap (f := fun v w ↦ ∫ u : ℝ, F v w u ∂μ) hG]
  have hF (v w u : ℝ) : F (1-v) w (1-u) =
      whittakerBetaDensity d e w*whittakerBetaDensity (a+b) c v*whittakerBetaDensity a b u*
        Complex.exp (-p*(log (1-w*(1-v*u)):ℂ)) := by
    unfold F
    rw [betaDensity_reflect,betaDensity_reflect,sub_sub_cancel,sub_sub_cancel,
      show 1-w+w*u*v = 1-w*(1-v*u) by ring]
    ring
  have hReflect (w : ℝ) : (∫ v in I, ∫ u in I, F v w u) = ∫ v in I, ∫ u in I, F (1-v) w (1-u) := by
    rw [show (∫ v in I, ∫ u in I, F (1-v) w (1-u)) = ∫ v in I, ∫ u in I, F v w (1-u) from
      integral_unitInterval_reflect (fun v ↦ ∫ u in I, F v w (1-u))]
    apply integral_congr_ae
    exact ae_of_all _ fun v ↦ (integral_unitInterval_reflect (F v w)).symm
  change (∫ w in I, ∫ v in I, ∫ u in I, F v w u) = _
  simp_rw [hReflect,hF]
  exact integral_whittakerRankThreeAngular a b c d e p ha hb hc hd he hShape hTail

end HalfSpaceKPZ.Polymer
