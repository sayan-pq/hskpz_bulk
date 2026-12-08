import AggarwalHuang.SimplePoleBoxIntegral
import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel

/-! # A genuine shared-endpoint Cauchy integral from real projection growth -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem real_projection_corner_signed_cauchy_integrable
    {r α β : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β)
    (U V : ℝ → ℂ) (hU : Measurable U) (hV : Measurable V)
    (hUpperU : ∀ q ∈ Icc (0:ℝ) 1,0 ≤ (U q).im)
    (hUpperV : ∀ p ∈ Icc (-(8*r)) (-r),0 ≤ (V p).im)
    (hGap : ∀ q ∈ Icc (0:ℝ) 1,∀ p ∈ Icc (-(8*r)) (-r),
      α*q+β*(-r-p) ≤ (U q).re-(V p).re) (e f : Bool) :
    let μ := ((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume.restrict (Icc (-(8*r)) (-r)))
    Integrable (fun p : ℝ×ℝ => (dysonConjugateIf e (U p.1)-dysonConjugateIf f (V p.2))⁻¹) μ ∧
      (∀ᵐ p : ℝ×ℝ ∂μ,dysonConjugateIf e (U p.1) ≠ dysonConjugateIf f (V p.2)) := by
  intro μ
  let J := Icc (0:ℝ) 1 ×ˢ Icc (-(8*r)) (-r)
  let R := 1+8*r
  let δ := min α β
  have hδ : 0 < δ := lt_min hα hβ
  have hR : 0 < R := by dsimp only [R];positivity
  have hSub : J ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    rintro p ⟨hp,hq⟩
    dsimp only [R]
    exact ⟨⟨by linarith only [hp.1,hr],by linarith only [hp.2,hr]⟩,
      ⟨by linarith only [hq.1],by linarith only [hq.2,hr]⟩⟩
  have hPole : Integrable (simplePoleBoxKernel 0 (-r)) μ := by
    have hFull := (integrable_simplePoleBoxKernel_and_integral_le hR 0 (-r)).1
    have hOn : IntegrableOn (simplePoleBoxKernel 0 (-r)) (Icc (-R) R ×ˢ Icc (-R) R) (volume.prod volume) := by
      simpa only [Measure.prod_restrict,IntegrableOn] using hFull
    have hSmall := hOn.mono_set hSub
    simpa only [μ,J,Measure.prod_restrict,IntegrableOn] using hSmall
  have hMem : ∀ᵐ p : ℝ×ℝ ∂μ,p ∈ J := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hNe : ∀ᵐ p : ℝ×ℝ ∂μ,p.2 ≠ -r :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (by
      simpa only [Set.mem_singleton_iff] using (Set.countable_singleton (-r)).ae_notMem (volume : Measure ℝ)))
  have hPoint (p : ℝ×ℝ) (hp : p ∈ J) (hpNe : p.2 ≠ -r) :
      U p.1 ≠ V p.2 ∧
      ‖(dysonConjugateIf e (U p.1)-dysonConjugateIf f (V p.2))⁻¹‖ ≤ δ⁻¹*simplePoleBoxKernel 0 (-r) p ∧
      dysonConjugateIf e (U p.1) ≠ dysonConjugateIf f (V p.2) := by
    have hq : 0 ≤ p.1 := hp.1.1
    have hd : 0 < -r-p.2 := sub_pos.mpr (lt_of_le_of_ne hp.2.2 hpNe)
    have hRe := hGap p.1 hp.1 p.2 hp.2
    have hD : 0 < ‖U p.1-V p.2‖ := by
      have hPos : 0 < α*p.1+β*(-r-p.2) := add_pos_of_nonneg_of_pos (mul_nonneg hα.le hq) (mul_pos hβ hd)
      exact (hPos.trans_le hRe).trans_le (by simpa only [Complex.sub_re] using Complex.re_le_norm (U p.1-V p.2))
    have hOrd : U p.1 ≠ V p.2 := sub_ne_zero.mp (norm_pos_iff.mp hD)
    have hScaled : δ*(p.1+(-r-p.2)) ≤ ‖U p.1-V p.2‖ := by
      have hOne := mul_le_mul_of_nonneg_right (min_le_left α β) hq
      have hTwo := mul_le_mul_of_nonneg_right (min_le_right α β) hd.le
      have hRealNorm : (U p.1).re-(V p.2).re ≤ ‖U p.1-V p.2‖ := by simpa only [Complex.sub_re] using Complex.re_le_norm (U p.1-V p.2)
      dsimp only [δ]
      nlinarith only [hOne,hTwo,hRe,hRealNorm]
    have hSqrt : Real.sqrt (p.1^2+(p.2+r)^2) ≤ p.1+(-r-p.2) := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨add_nonneg hq hd.le,?_⟩
      nlinarith only [mul_nonneg hq hd.le]
    have hPlanar : Real.sqrt (p.1^2+(p.2+r)^2) ≤ δ⁻¹*‖U p.1-V p.2‖ := by
      apply hSqrt.trans
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hScaled)
    have hS : 0 < Real.sqrt (p.1^2+(p.2+r)^2) := Real.sqrt_pos.mpr (by
      have hSq : 0 < (p.2+r)^2 := sq_pos_of_ne_zero (by linarith only [hd])
      positivity)
    have hInv : ‖U p.1-V p.2‖⁻¹ ≤ δ⁻¹*simplePoleBoxKernel 0 (-r) p := by
      have h : (1:ℝ)/‖U p.1-V p.2‖ ≤ δ⁻¹/Real.sqrt (p.1^2+(p.2+r)^2) :=
        (div_le_div_iff₀ hD hS).mpr (by simpa only [one_mul] using hPlanar)
      simpa only [simplePoleBoxKernel,verticalPoleSlice,sub_zero,sub_neg_eq_add,one_div,div_eq_mul_inv,one_mul] using h
    have hRefInv := inv_norm_sub_dysonConjugateIf_le (hUpperU _ hp.1) (hUpperV _ hp.2) hOrd e f
    have hDist := norm_sub_le_norm_conjugateIf_sub (hUpperU _ hp.1) (hUpperV _ hp.2) e f
    have hSigned : dysonConjugateIf e (U p.1) ≠ dysonConjugateIf f (V p.2) := by
      intro he
      rw [he,sub_self,norm_zero] at hDist
      linarith only [hD,hDist]
    exact ⟨hOrd,by simpa only [norm_inv] using hRefInv.trans hInv,hSigned⟩
  have hEnvelope : Integrable (fun p => δ⁻¹*simplePoleBoxKernel 0 (-r) p) μ := hPole.const_mul _
  have hM : Measurable (fun p : ℝ×ℝ => (dysonConjugateIf e (U p.1)-dysonConjugateIf f (V p.2))⁻¹) :=
    (((continuous_dysonConjugateIf e).measurable.comp (hU.comp measurable_fst)).sub
      ((continuous_dysonConjugateIf f).measurable.comp (hV.comp measurable_snd))).inv
  refine ⟨hEnvelope.mono' hM.aestronglyMeasurable ?_,?_⟩
  · filter_upwards [hMem,hNe] with p hp hpNe
    exact (hPoint p hp hpNe).2.1
  · filter_upwards [hMem,hNe] with p hp hpNe
    exact (hPoint p hp hpNe).2.2

end
end AggarwalHuang
