import AggarwalHuang.DysonFarLeftSecondCapNativeIntegral
import AggarwalHuang.DysonFarStripGaussianDecay
import AggarwalHuang.DysonGraphColoredGaussianSinglePoleNativeProduct

/-! # Source-level real-gap cap bound, with genuine whole-graph Cauchy L1 -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 5000000

theorem dyson_source_far_left_second_cap_native_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t a u₁ v₁ A P BA MA BB MB d L h T : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹)
    (k₁ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hab : dysonGraphEdge t x u₁ v₁ ≤ a)
    (GA GB : VerticalGraph)
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume) (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume) (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (hRefA : ∀ y,GA.path (-y)=conj (GA.path y)) (hRefB : ∀ y,GB.path (-y)=conj (GB.path y))
    (S : ℝ → ℂ) (hSD : Differentiable ℝ S) (hSDC : Continuous (deriv S)) (hSU : ∀ r,0 < (S r).im)
    (hSP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (left : Bool) (hd : 0 < d)
    (hDA : ∀ r ∈ radialFarArm (dysonResidueRadialCutoff x u₁ v₁ P) left,∀ y,d ≤ ‖GA.path y-S r‖)
    (hDB : ∀ r ∈ radialFarArm (dysonResidueRadialCutoff x u₁ v₁ P) left,∀ y,d ≤ ‖GB.path y-S r‖)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hL4 : 4 ≤ L) (hSource : A+1 ≤ L)
    (hLE : 2*|a| ≤ L) (hLBA : 2*BA ≤ L) (hLBB : 2*BB ≤ L)
    (cR cL : ℝ) (hLCap : cL < -L) (hRCap : -L < cR)
    (J : Set ℝ) (hJ : MeasurableSet J)
    (hJFar : J ⊆ radialFarArm (dysonResidueRadialCutoff x u₁ v₁ P) left)
    (hJT : J ⊆ Icc (-T) T)
    (hJGap : ∀ r ∈ J,-L/2 ≤ (S r).re)
    (hJLines : ∀ r ∈ J,cL < (S r).re ∧ (S r).re < cR) :
    let b := dysonGraphEdge t x u₁ v₁
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
    let R0 := Real.exp (((a-b)/t)*|(a+b)/2|)
    let R := Real.exp (((a-b)/t)*(BA+|(a+b)/2|))
    let NA := ∫ y,‖GA.velocity y*Fa (GA.path y)‖
    let NB := ∫ y,‖GB.velocity y*Fb (GB.path y)‖
    let Single := (‖Fb (stieltjesSpectralPoint u₁ v₁)‖⁻¹/d)*NA*(20000000*P^3*Real.log P)
    ∀ e f : Bool,
      let μ := (volume.restrict (Icc 0 h)).prod (volume.restrict J)
      let F := dysonCombinedSecondVerticalCapKernel x GA GB t a b cR cL (-L) S e f
      Integrable F μ ∧ (∫ p,‖F p‖ ∂μ) ≤
        h*(4*C/L^2)*(R0*Single+Real.exp (-L^2/(16*t))*((NA+R*NB)/d)*(∫ r in J,‖deriv S r‖)) := by
  intro b Fa Fb C R0 R NA NB Single e f μ F
  have hL : 0 < L := by linarith only [hL4]
  have hSMeas := hSD.continuous.measurable
  obtain ⟨hIFar,hBFar⟩ := dyson_graph_gaussian_mixedColor_singlePole_native_product_integrable_of_source
    x ht hv₁ hMass₁ k₁ hBand₁ hP hN hTime hInv hA hAP hX ha a S hSD hSU hSP left
    GA hBA hVA hMA hRefA hd hDA false f
  change Integrable (dysonGraphColoredGaussianSinglePoleNativeProduct x t a b GA S false f) _ at hIFar
  change (∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a b GA S false f p‖ ∂_) ≤ Single at hBFar
  have hMeasure : (volume : Measure ℝ).prod (volume.restrict J) ≤
      volume.prod (volume.restrict (radialFarArm (dysonResidueRadialCutoff x u₁ v₁ P) left)) := by
    have hMeasureEq (K : Set ℝ) : (volume : Measure ℝ).prod (volume.restrict K)=
        (volume.prod volume).restrict (univ ×ˢ K) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)) univ K)
    rw [hMeasureEq,hMeasureEq]
    exact Measure.restrict_mono_ae (ae_of_all _ fun p hp => ⟨hp.1,hJFar hp.2⟩)
  have hIJ := hIFar.mono_measure hMeasure
  have hBJ : (∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a b GA S false f p‖
      ∂(volume : Measure ℝ).prod (volume.restrict J)) ≤ Single :=
    (integral_mono_measure hMeasure (ae_of_all _ fun _ => norm_nonneg _) hIFar.norm).trans hBFar
  have hSpeed : IntegrableOn (fun r => ‖deriv S r‖) J :=
    (hSDC.norm.continuousOn.integrableOn_Icc).mono_set hJT
  have hReal (r : ℝ) : (dysonConjugateIf f (S r)).re=(S r).re := by
    cases f <;> simp [dysonConjugateIf]
  have hCapRe (y : ℝ) : (dysonConjugateIf e (((-L:ℝ):ℂ)+(y:ℂ)*I)).re= -L := by
    cases e <;> simp [dysonConjugateIf]
  have hCapGeom (y : ℝ) (hy : y ∈ Icc 0 h) (r : ℝ) (hr : r ∈ J) :
      let cap := dysonConjugateIf e (((-L:ℝ):ℂ)+(y:ℂ)*I)
      let z := dysonConjugateIf f (S r)
      (∀ i,cap ≠ (x i:ℂ)) ∧ (∀ i,z ≠ (x i:ℂ)) ∧
      cap.re ≤ (GA.path cap.im).re ∧ cap.re ≤ (GB.path cap.im).re ∧
      cap.re < cR ∧ z.re < cR ∧ cL < cap.re ∧ cL < z.re ∧
      BA+L/2 ≤ |cap.re| ∧ BB+L/2 ≤ |cap.re| ∧ L/2 ≤ ‖cap-z‖ ∧
      (∀ w,d ≤ ‖GA.path w-z‖) ∧ (∀ w,d ≤ ‖GB.path w-z‖) := by
    intro cap z
    have hCR : cap.re= -L := hCapRe y
    have hZR : z.re=(S r).re := hReal r
    have hCN (i : Fin (m+1)) : cap ≠ (x i:ℂ) := by
      intro he
      have h := congrArg Complex.re he
      simp only [Complex.ofReal_re,hCR] at h
      have hNode := neg_le_abs (x i)
      linarith only [h,hX i,hSource,hNode]
    have hZN (i : Fin (m+1)) : z ≠ (x i:ℂ) := by
      have hIm : z.im ≠ 0 := by
        cases f <;> simpa only [z,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_im,neg_ne_zero]
          using (hSU r).ne'
      intro he
      exact hIm (by rw [he];exact Complex.ofReal_im _)
    have hGA := neg_le_of_abs_le (hBA cap.im)
    have hGB := neg_le_of_abs_le (hBB cap.im)
    have hExtA : BA+L/2 ≤ |cap.re| := by rw [hCR,abs_neg,abs_of_pos hL];linarith only [hLBA]
    have hExtB : BB+L/2 ≤ |cap.re| := by rw [hCR,abs_neg,abs_of_pos hL];linarith only [hLBB]
    have hGap : L/2 ≤ ‖cap-z‖ := by
      have hR : L/2 ≤ |(cap-z).re| := by
        rw [Complex.sub_re,hCR,hZR,abs_of_nonpos (by linarith only [hJGap r hr,hL])]
        linarith only [hJGap r hr]
      exact hR.trans (Complex.abs_re_le_norm _)
    refine ⟨hCN,hZN,by linarith only [hGA,hLBA,hCR,hL],by linarith only [hGB,hLBB,hCR,hL],
      by simpa only [hCR] using hRCap,by simpa only [hZR] using (hJLines r hr).2,
      by simpa only [hCR] using hLCap,by simpa only [hZR] using (hJLines r hr).1,
      hExtA,hExtB,hGap,?_,?_⟩
    · intro w
      simpa only [z,dysonConjugateIf,Bool.false_eq_true,if_false] using
        GA.uniform_signed_pole_distance_of_reflection hRefA (hDA r (hJFar hr)) false f w
    · intro w
      simpa only [z,dysonConjugateIf,Bool.false_eq_true,if_false] using
        GB.uniform_signed_pole_distance_of_reflection hRefB (hDB r (hJFar hr)) false f w
  have hInvCap (y : ℝ) (hy : y ∈ Icc 0 h) :
      ‖(Fa (dysonConjugateIf e (((-L:ℝ):ℂ)+(y:ℂ)*I)))⁻¹‖ ≤ Real.exp (-L^2/(16*t)) := by
    have hY : |y| ≤ 1 := (abs_of_nonneg hy.1).trans_le (hy.2.trans hh1)
    cases e
    · simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,verticalLinePoint,neg_sq] using
        norm_inverse_gaussian_dyson_far_vertical_strip_le x ht a (-L) A y hX
          (by simpa only [abs_neg,abs_of_pos hL] using hSource)
          (by simpa only [abs_neg,abs_of_pos hL] using hLE)
          (by simpa only [abs_neg,abs_of_pos hL] using hL4) hY
    · have h := norm_inverse_gaussian_dyson_far_vertical_strip_le x ht a (-L) A (-y) hX
          (by simpa only [abs_neg,abs_of_pos hL] using hSource)
          (by simpa only [abs_neg,abs_of_pos hL] using hLE)
          (by simpa only [abs_neg,abs_of_pos hL] using hL4) (by simpa only [abs_neg] using hY)
      simpa only [dysonConjugateIf,if_true,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,map_neg,
        Complex.ofReal_neg,neg_mul,mul_neg,verticalLinePoint,neg_sq,Fa] using h
  obtain ⟨hI,hBound⟩ := dyson_combined_far_left_second_cap_native_integrable_bound x ht hab hL hd hh
    GA GB hBA hVA hMA hBB hVB hMB cR cL (-L) S hSD J hJ e f hIJ hSpeed (by linarith only [hL]) hCapGeom hInvCap
  refine ⟨hI,hBound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hBJ (Real.exp_nonneg _)) _)
    (mul_nonneg hh (by positivity))

end
end AggarwalHuang
