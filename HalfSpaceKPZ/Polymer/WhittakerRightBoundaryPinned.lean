module

public import HalfSpaceKPZ.Polymer.WhittakerPinnedBumpStade
public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundarySharedInput

/-! # Pinning the unit-rate right boundary rank step -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 650000

@[expose] def normalizedRightBaxter {n : ℕ} (a : ℝ) (y : Fin (n+1) → ℝ) : ℂ :=
  ∫ z : Fin (n+1) → ℝ, whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates y)
    (whittakerLogCoordinates z)*whittakerNormalizedRightBoundary n (a:ℂ) 1 z

private theorem measurable_normalizedRightBaxter {n : ℕ} (a : ℝ) :
    Measurable (normalizedRightBaxter (n := n) a) :=
  ((continuous_whittakerBaxterKernel_logs (n := n+1) (a:ℂ)).measurable.mul
    ((measurable_whittakerNormalizedRightBoundary n (a:ℂ) 1).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

private theorem exists_norm_normalizedRightBaxter_le {n : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Fin (n+1) → ℝ, ‖normalizedRightBaxter a y‖ ≤
      D*‖grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (-y)‖ := by
  obtain ⟨C,hC,hS⟩ := exists_norm_whittakerNormalizedRightBoundary_le n ha (show (0:ℝ) ≤ 1 by positivity)
  refine ⟨C*(Real.Gamma a)^(n+1),by positivity [Real.Gamma_pos_of_pos ha],fun y ↦ ?_⟩
  obtain ⟨hI,hV⟩ := norm_grskWhittaker_regularLink_eq a y ha
  unfold normalizedRightBaxter
  refine (norm_integral_le_of_norm_le (hI.norm.const_mul C) (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
  · rw [norm_mul]
    have hB := norm_whittakerTerminalLaplace_le_one z (show (0:ℝ) ≤ 1 by positivity)
    have hN := (hS z).trans (mul_le_mul_of_nonneg_right
      (show C*‖whittakerTerminalLaplace 1 (whittakerLogCoordinates z)‖ ≤ C by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hC) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hN (norm_nonneg _)).trans_eq (by
      rw [norm_mul]; ring)
  · rw [integral_const_mul,hV]
    exact (mul_assoc C _ _).symm

theorem normalizedRightBaxter_ofReal_norm {n : ℕ} (a : ℝ) (y : Fin (n+1) → ℝ) :
    (‖normalizedRightBaxter a y‖:ℂ) = normalizedRightBaxter a y := by
  let f (z : Fin (n+1) → ℝ) := whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates y)
    (whittakerLogCoordinates z)*whittakerNormalizedRightBoundary n (a:ℂ) 1 z
  have hf (z : Fin (n+1) → ℝ) : (‖f z‖:ℂ) = f z := by
    unfold f
    rw [norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerBaxterKernel,Complex.ofReal_re]
    congr 1
    have hP := ofReal_norm_whittakerRightTrapezoidProfile n a 1 z
    have hC : (‖whittakerLogCharacter (a:ℂ) z‖:ℂ) = whittakerLogCharacter (a:ℂ) z := by
      simp only [whittakerLogCharacter,← Complex.ofReal_mul,← Complex.ofReal_exp,
        Complex.norm_of_nonneg (exp_pos _).le]
    rw [whittakerRightTrapezoidProfile_eq_character,norm_mul,Complex.ofReal_mul,hC] at hP
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hP
  change (‖∫ z, f z‖:ℂ) = ∫ z, f z
  rw [← integral_norm_eq_norm_integral_of_real_nonneg f hf, ← integral_complex_ofReal]
  simp_rw [hf]

theorem rightTransform_eq_pinned {n : ℕ} (ell : Fin (n+2) → ℂ) (b : ℝ)
    (hb : 0 < b) (hell : ∀ i, 0 < (ell i).re) :
    whittakerRightTrapezoidTransform ell (b:ℂ) 1 =
      (∏ i, Complex.Gamma (ell i))*∫ y, whittakerPinnedUpper ell y*normalizedRightBaxter (2*b) y := by
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let W (x : X) := grskComplexWhittakerIntegral (fun i ↦ -ell i) (-x)
  let W₀ {k : ℕ} (x : Fin (k+1) → ℝ) := grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (-x)
  let B (x : X) := whittakerTerminalLaplace 1 (whittakerLogCoordinates x)
  let L (x : X) (y : Y) := whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates y)
  let H := normalizedRightBaxter (n := n) (2*b)
  let F (z : X × Y) := (B z.1*W z.1)*(L z.1 z.2*H z.2)
  let C := ∏ i, Complex.Gamma (ell i)
  have ha : 0 < 2*b := by positivity
  have htwob : ((2*b:ℝ):ℂ) = 2*(b:ℂ) := by push_cast; ring
  have hB (x : X) : B x = (exp (-1*exp (-x (Fin.last (n+1))):ℝ):ℂ) := by
    unfold B whittakerTerminalLaplace whittakerLogCoordinates
    rw [exp_neg,div_eq_mul_inv,Complex.ofReal_exp]
  obtain ⟨D,hD,hH⟩ := exists_norm_normalizedRightBaxter_le (n := n) ha
  have mB : Measurable B := (continuous_whittakerTerminalLaplace_logs 1).measurable
  have mW : Measurable W := (measurable_grskComplexWhittakerIntegral _).comp measurable_neg
  have mL : Measurable (fun z : X × Y ↦ L z.1 z.2) :=
    (continuous_whittakerGiventalLink_logs (n := n+1) 0).measurable
  have mH : Measurable H := measurable_normalizedRightBaxter _
  have mF : Measurable F := ((mB.mul mW).comp measurable_fst).mul
    (mL.mul (mH.comp measurable_snd))
  have hMajorant : Integrable (fun x : X ↦ B x*W x*W₀ x) := by
    have hI := integrable_grskComplexBumpStade_southeast_laplace ell (fun _ ↦ 0)
      (fun i _ ↦ by simpa only [add_zero] using hell i) zero_lt_one
    have hN := (Measure.measurePreserving_neg (volume : Measure X)).integrable_comp_of_integrable hI
    apply hN.congr
    exact ae_of_all _ fun x ↦ by
      simp only [Function.comp_apply,neg_zero]
      change ((exp (-1*exp (-x (Fin.last (n+1)))):ℝ):ℂ)*W₀ x*W x = _
      rw [← hB]
      ring
  have hL (x : X) : Integrable (fun y : Y ↦ L x y*W₀ y) ∧
      (∫ y : Y, ‖L x y*W₀ y‖) = ‖W₀ x‖ := norm_grskWhittaker_rankLink_eq x
  have hHF (y : Y) : ‖H y‖ ≤ D*‖W₀ y‖ := hH y
  have hF : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff mF.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun x ↦ ?_
      have hI : Integrable (fun y : Y ↦ L x y*H y) := by
        refine ((hL x).1.norm.const_mul D).mono'
          (mL.comp (measurable_const.prodMk measurable_id) |>.mul mH).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        simp only [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hHF y) (norm_nonneg (L x y))).trans_eq (by ring)
      change Integrable (fun y : Y ↦ (B x*W x)*(L x y*H y))
      exact hI.const_mul (B x*W x)
    · apply (hMajorant.norm.const_mul D).mono'
        mF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      exact ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hBound (y : Y) : ‖F (x,y)‖ ≤
            (D*‖B x*W x‖)*‖L x y*W₀ y‖ := by
          change ‖(B x*W x)*(L x y*H y)‖ ≤ _
          rw [norm_mul (B x*W x),norm_mul (L x y) (H y),norm_mul (L x y) (W₀ y)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hHF y)
            (norm_nonneg (L x y))) (norm_nonneg (B x*W x))).trans_eq (by ring)
        calc
          _ ≤ ∫ y : Y, (D*‖B x*W x‖)*‖L x y*W₀ y‖ := by
            apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((hL x).1.norm.const_mul _) (ae_of_all _ hBound)
          _ = _ := by rw [integral_const_mul,(hL x).2,norm_mul (B x*W x),mul_assoc]
  have hOuter (x : X) : (∫ y : Y, F (x,y)) = W x*whittakerNormalizedRightBoundary (n+1) (2*(b:ℂ)) 1 x := by
    change (∫ y : Y, (B x*W x)*(L x y*H y)) = _
    rw [integral_const_mul,whittakerNormalizedRightBoundary]
    change B x*W x*(∫ y : Y, L x y*H y) = _
    rw [← htwob]
    change B x*W x*(∫ y : Y, L x y*H y) = W x*(B x*(∫ y : Y, L x y*H y))
    ring
  have hInner (y : Y) : (∫ x : X, F (x,y)) = C*(whittakerPinnedUpper ell y*H y) := by
    have he (x : X) : F (x,y) = (B x*L x y*W x)*H y := by unfold F; ring
    simp_rw [he,integral_mul_const]
    have hp := integral_whittakerTerminalGivental_zero_grskWhittaker (fun i ↦ -ell i)
      (fun i ↦ by simpa only [Complex.neg_re,neg_lt_zero] using hell i) zero_lt_one y
    simp only [neg_neg,log_one] at hp
    change (∫ x : X, B x*L x y*W x) = C*whittakerPinnedUpper ell y at hp
    rw [hp]
    ring
  have hGauge (x : X) :
      grskComplexWhittakerIntegral (fun i ↦ -ell i-2*(b:ℂ)) (-x) *
        whittakerRightTrapezoidProfile (n+1) (2*(b:ℂ)) 1 x =
      W x*whittakerNormalizedRightBoundary (n+1) (2*(b:ℂ)) 1 x := by
    rw [whittakerRightTrapezoidProfile_eq_character,← mul_assoc]
    have h := grskComplexWhittakerIntegral_shift (fun i ↦ -ell i-2*(b:ℂ)) (2*(b:ℂ)) (-x)
    have hs : (∑ i, (((-x) i:ℝ):ℂ)) = -(∑ i, (x i:ℂ)) := by
      change (∑ i, ((-x i:ℝ):ℂ)) = _
      simp only [Complex.ofReal_neg,sum_neg_distrib]
    simp only [sub_add_cancel,hs,neg_mul,mul_neg,neg_neg] at h
    congr 1
    rw [mul_comm]
    simpa only [W,whittakerLogCharacter,Complex.ofReal_sum] using h.symm
  change (∫ x : X, grskComplexWhittakerIntegral (fun i ↦ -ell i-2*(b:ℂ)) (-x) *
    whittakerRightTrapezoidProfile (n+1) (2*(b:ℂ)) 1 x) = C*∫ y : Y, whittakerPinnedUpper ell y*H y
  simp_rw [hGauge,← hOuter]
  rw [integral_integral_swap (f := fun x y ↦ F (x,y)) hF]
  simp_rw [hInner,integral_const_mul]

end HalfSpaceKPZ.Polymer
