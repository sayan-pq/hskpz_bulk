import AggarwalHuang.DysonFiniteRightCrossReflection
import AggarwalHuang.DysonNegConjugateAscentArc
import AggarwalHuang.DysonRightReflectedBranchCorrection

/-! # The finite right RG principal pair and its original observation color -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_distinct_ascent_right_residue_graph_integrable_eq_principal_correction
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b c d : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hOrder : dysonGraphEdge t x u₁ v₁ < dysonGraphEdge t x u₂ v₂)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (GA GB : VerticalGraph) {L M : ℝ}
    (hBoundB : ∀ y,|(GB.path y).re| ≤ L) (hVelB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ M)
    (hReflectionA : ∀ y,GA.path (-y)=conj (GA.path y))
    (hReflectionB : ∀ y,GB.path (-y)=conj (GB.path y))
    (hWARight : ∀ q ∈ Icc a b,
      (GA.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re <
        (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re)
    (hZARight : ∀ r ∈ Icc c d,
      (GA.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).im).re <
        (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).re)
    (hWBRight : ∀ q ∈ Icc a b,
      (GB.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re <
        (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re)
    (hZBRight : ∀ r ∈ Icc c d,
      (GB.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).im).re <
        (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).re)
    (cR : ℝ)
    (hWR : ∀ q ∈ Icc a b,(positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re < cR)
    (hZR : ∀ r ∈ Icc c d,(positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r).re < cR) :
    let E := dysonGraphEdge t x u₂ v₂
    let E' := dysonGraphEdge t x u₁ v₁
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
    let B := dysonGlobalAscentArc x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
    let K := dysonCovarianceResidueGraphCrossOuterKernel x GA GB t E E' cR
    (∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) ∧
    nativeFourReflectedDoubleIntegral A B K=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (conj (nativeOriginalColoredPrincipalPair (fun i => -x i) t (-E') (-E)
          GB.negConj B.negConj A.negConj)+
        nativeRightReflectedBranchCorrectionPair B A (dysonGraphCountIntegrand x t E' GB)) := by
  intro E E' A B K
  have hMassN₁ : dysonHeightMass (fun i => -x i) (-u₁) v₁=t⁻¹ := by
    simpa only [dysonHeightMass_neg_source] using hMass₁
  have hMassN₂ : dysonHeightMass (fun i => -x i) (-u₂) v₂=t⁻¹ := by
    simpa only [dysonHeightMass_neg_source] using hMass₂
  have hNOrder : dysonGraphEdge t (fun i => -x i) (-u₂) v₂ <
      dysonGraphEdge t (fun i => -x i) (-u₁) v₁ := by
    simp only [dysonGraphEdge_neg_source]
    linarith only [hOrder]
  have hNExt (Q : C(Ioi (0:ℝ),ℂ)) (u v q : ℝ) :
      positiveCurveExtension (negConjugatePhaseCurve Q) (stieltjesSpectralPoint (-u) v) q=
        -conj (positiveCurveExtension Q (stieltjesSpectralPoint u v) q) := by
    rw [stieltjesSpectralPoint_neg_re,positiveCurveExtension_negConjugatePhaseCurve]
  have hNLeft (G : VerticalGraph) {z : ℂ} (hz : (G.path z.im).re < z.re) :
      (-conj z).re < (G.negConj.path (-conj z).im).re := by
    simp only [G.negConj_path,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,neg_neg]
    linarith only [hz]
  have hNReflect (G : VerticalGraph) (h : ∀ y,G.path (-y)=conj (G.path y)) :
      ∀ y,G.negConj.path (-y)=conj (G.negConj.path y) := by
    intro y
    simp only [G.negConj_path,h,map_neg,Complex.conj_conj]
  have hNLeftWB (q : ℝ) (hq : q ∈ Icc a b) :
      (positiveCurveExtension (negConjugatePhaseCurve W) (stieltjesSpectralPoint (-u₁) v₁) q).re <
        (GB.negConj.path (positiveCurveExtension (negConjugatePhaseCurve W)
          (stieltjesSpectralPoint (-u₁) v₁) q).im).re := by
    rw [hNExt]
    exact hNLeft GB (hWBRight q hq)
  have hNLeftZB (q : ℝ) (hq : q ∈ Icc c d) :
      (positiveCurveExtension (negConjugatePhaseCurve Z) (stieltjesSpectralPoint (-u₂) v₂) q).re <
        (GB.negConj.path (positiveCurveExtension (negConjugatePhaseCurve Z)
          (stieltjesSpectralPoint (-u₂) v₂) q).im).re := by
    rw [hNExt]
    exact hNLeft GB (hZBRight q hq)
  have hNLeftWA (q : ℝ) (hq : q ∈ Icc a b) :
      (positiveCurveExtension (negConjugatePhaseCurve W) (stieltjesSpectralPoint (-u₁) v₁) q).re <
        (GA.negConj.path (positiveCurveExtension (negConjugatePhaseCurve W)
          (stieltjesSpectralPoint (-u₁) v₁) q).im).re := by
    rw [hNExt]
    exact hNLeft GA (hWARight q hq)
  have hNLeftZA (q : ℝ) (hq : q ∈ Icc c d) :
      (positiveCurveExtension (negConjugatePhaseCurve Z) (stieltjesSpectralPoint (-u₂) v₂) q).re <
        (GA.negConj.path (positiveCurveExtension (negConjugatePhaseCurve Z)
          (stieltjesSpectralPoint (-u₂) v₂) q).im).re := by
    rw [hNExt]
    exact hNLeft GA (hZARight q hq)
  have hNWR (q : ℝ) (hq : q ∈ Icc a b) :
      -cR < (positiveCurveExtension (negConjugatePhaseCurve W) (stieltjesSpectralPoint (-u₁) v₁) q).re := by
    rw [hNExt]
    simp only [Complex.neg_re,Complex.conj_re]
    linarith only [hWR q hq]
  have hNZR (q : ℝ) (hq : q ∈ Icc c d) :
      -cR < (positiveCurveExtension (negConjugatePhaseCurve Z) (stieltjesSpectralPoint (-u₂) v₂) q).re := by
    rw [hNExt]
    simp only [Complex.neg_re,Complex.conj_re]
    linarith only [hZR q hq]
  have hLeft := dyson_distinct_ascent_left_graph_residue_integrable_eq_principal_correction
    (fun i => -x i) ht hv₂ hv₁ hMassN₂ hMassN₁ hNOrder
    (negConjugatePhaseCurve Z) (negConjugatePhaseCurve W)
    (negConjugatePhaseCurve_upper Z hZUpper) (negConjugatePhaseCurve_upper W hWUpper)
    (negConjugatePhaseCurve_ascent_phase x t u₂ v₂ hv₂ Z hZUpper hZPhase)
    (negConjugatePhaseCurve_ascent_phase x t u₁ v₁ hv₁ W hWUpper hWPhase)
    hc hcd ha hab GB.negConj (GB.negConj_real_bound hBoundB)
    (GB.negConj_velocity_aestronglyMeasurable hVelB) (GB.negConj_velocity_bound hMB)
    (hNReflect GB hReflectionB) hNLeftZB hNLeftWB
    GA.negConj (hNReflect GA hReflectionA) (-cR) hNLeftZA hNLeftWA hNZR hNWR
  have hAN := dysonGlobalAscentArc_negConjugate x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
  have hBN := dysonGlobalAscentArc_negConjugate x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
  have hMirror :
      (∀ e f : Bool,Integrable
        (dysonNativeProductKernel (if e then B.negConj.conjugate else B.negConj)
          (if f then A.negConj.conjugate else A.negConj)
          (dysonCovarianceGraphResidueCrossOuterKernel (fun i => -x i)
            GB.negConj GA.negConj t (-E') (-E) (-cR)))
        ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b)))) ∧
      nativeFourReflectedDoubleIntegral B.negConj A.negConj
        (dysonCovarianceGraphResidueCrossOuterKernel (fun i => -x i)
          GB.negConj GA.negConj t (-E') (-E) (-cR))=
        -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
          (nativeOriginalColoredPrincipalPair (fun i => -x i) t (-E') (-E) GB.negConj B.negConj A.negConj+
            nativeOriginalColoredBranchCorrectionPair (fun i => -x i) t (-E') (-E) GB.negConj B.negConj A.negConj) := by
    simpa only [dysonGraphEdge_neg_source,hAN,hBN] using hLeft
  obtain ⟨hI,hEq⟩ := dysonCovarianceResidueGraphCross_four_reflected_native_of_mirrored_integrable
    A B hab hcd x GA GB t E E' cR hReflectionA
    (fun q hq => ne_of_lt (hWARight q hq)) (fun r hr => ne_of_lt (hZARight r hr))
    (fun q hq => ne_of_gt (hWR q hq)) (fun r hr => ne_of_gt (hZR r hr)) hMirror.1
  have hUpperB (q : ℝ) (hq : q ∈ Icc c d) : 0 < (B.path q).im := by
    have hq0 := hc.trans_le hq.1
    simpa only [B,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos Z _ hq0]
      using hZUpper ⟨q,hq0⟩
  have hCorrection := conj_original_colored_right_coefficient x ht E' E GB hBoundB hVelB hMB hReflectionB
    hcd hab B A hUpperB (fun r hr => ne_of_lt (hZBRight r hr)) (fun q hq => ne_of_lt (hWBRight q hq))
  refine ⟨hI,?_⟩
  rw [hEq,hMirror.2,mul_add,map_add,hCorrection]
  simp only [map_mul,map_neg,map_pow,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  ring

end
end AggarwalHuang
