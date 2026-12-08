import AggarwalHuang.DysonGraphProductGlobalCapDomination
import AggarwalHuang.FourPoleNearFarBoxIntegral
import AggarwalHuang.DysonGraphProductVerticalCapMeasurable

/-! # Graph-product caps vanish uniformly over all radial core cutoffs -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def dysonRadialVerticalCapKernel {n : ℕ} (x : Fin n → ℝ) (t a b U : ℝ)
    (G₁ G₂ : VerticalGraph) (S : ℝ → ℂ) (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  dysonConjugateIf f (deriv S p.1)*dysonConjugateIf e I*
    dysonGraphTwoPoleOuterKernel x t a b G₁ G₂
      (dysonConjugateIf e (verticalLinePoint U p.2)) (dysonConjugateIf f (S p.1))

private theorem measurable_radial_cap_pullback
    (K : ℂ × ℂ → ℂ) (hK : Measurable K) (U : ℝ) (S : ℝ → ℂ)
    (hS : Continuous S) (hD : Continuous (deriv S)) (e f : Bool) :
    Measurable (fun p : ℝ × ℝ =>
      dysonConjugateIf f (deriv S p.1)*dysonConjugateIf e I*
        K (dysonConjugateIf e (verticalLinePoint U p.2),dysonConjugateIf f (S p.1))) := by
  have hLine : Continuous (fun p : ℝ × ℝ => verticalLinePoint U p.2) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hMap : Measurable (fun p : ℝ × ℝ =>
      (dysonConjugateIf e (verticalLinePoint U p.2),dysonConjugateIf f (S p.1))) :=
    ((continuous_dysonConjugateIf e).comp hLine).measurable.prodMk
      (((continuous_dysonConjugateIf f).comp hS).measurable.comp measurable_fst)
  have hVel : Measurable (fun p : ℝ × ℝ => dysonConjugateIf f (deriv S p.1)*dysonConjugateIf e I) :=
    (((continuous_dysonConjugateIf f).comp hD).measurable.comp measurable_fst).mul_const _
  exact hVel.mul (hK.comp hMap)

theorem measurable_dysonRadialVerticalCapKernel {n : ℕ} (x : Fin n → ℝ) (t a b U : ℝ)
    (G₁ G₂ : VerticalGraph) (S : ℝ → ℂ) (hS : Continuous S) (hD : Continuous (deriv S)) (e f : Bool) :
    Measurable (dysonRadialVerticalCapKernel x t a b U G₁ G₂ S e f) := by
  exact measurable_radial_cap_pullback
    (fun z : ℂ × ℂ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z.1 z.2)
    (measurable_dysonGraphTwoPoleOuterKernel x t a b G₁ G₂) U S hS hD e f

set_option maxHeartbeats 1000000 in
theorem exists_dyson_whole_radial_graphProduct_cap_bound {n : ℕ}
    (x : Fin n → ℝ) {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ)
    (a b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (offset₁ offset₂ : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=offset₁+(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hSUpper : ∀ r,0 < (S r).im)
    (hSPhase : ∀ r,finiteDysonPhase t a x (S r)=offset₂+((κ*r^2/2:ℝ):ℂ))
    (e f : Bool)
    (hOff₁ : ∀ᵐ r ∂volume,(G₁.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re)
    (hOff₂ : ∀ᵐ r ∂volume,(G₂.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ q in atTop,
      let K := dysonRadialVerticalCapKernel x t a b (Z q).re G₁ G₂ S e f
      Integrable K (volume.prod (volume.restrict (Ioc (0:ℝ) (Z q).im))) ∧
      (∫ p,‖K p‖ ∂volume.prod (volume.restrict (Ioc (0:ℝ) (Z q).im))) ≤ C*(Z q).im ∧
      ∀ l u : ℝ,l ≤ u → ‖∫ y in (0:ℝ)..(Z q).im,∫ r in l..u,K (r,y)‖ ≤ C*(Z q).im := by
  obtain ⟨D,hD,hBound⟩ := exists_dysonGraphProduct_cap_global_ascent_bound x ht hκ.le a b A hSource
    G₁ G₂ hB₁ hVel₁ hM₁ hB₂ hVel₂ hM₂ offset₁ offset₂ Z hUpper hPhase S hSUpper hSPhase e f
  let W := fun r => ‖deriv S r‖*‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (S r))⁻¹‖
  have hW : Integrable W := integrable_dyson_quadratic_ascent_inverseGaussian_arclength x ht hκ a offset₂ S hDiff hDeriv hSUpper hSPhase
  let C := D*(∫ r,W r)
  have hC : 0 ≤ C := mul_nonneg hD (integral_nonneg (fun r => by dsimp only [W];positivity))
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound] with q hq
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (Z q).im)
  let K := dysonRadialVerticalCapKernel x t a b (Z q).re G₁ G₂ S e f
  have hMeas : AEStronglyMeasurable K (volume.prod ν) :=
    (measurable_dysonRadialVerticalCapKernel x t a b (Z q).re G₁ G₂ S hDiff.continuous hDeriv e f).aestronglyMeasurable
  have hAE₁ : ∀ᵐ p : ℝ×ℝ ∂volume.prod ν,
      (G₁.path (dysonConjugateIf f (S p.1)).im).re ≠ (dysonConjugateIf f (S p.1)).re :=
    Measure.quasiMeasurePreserving_fst.ae hOff₁
  have hAE₂ : ∀ᵐ p : ℝ×ℝ ∂volume.prod ν,
      (G₂.path (dysonConjugateIf f (S p.1)).im).re ≠ (dysonConjugateIf f (S p.1)).re :=
    Measure.quasiMeasurePreserving_fst.ae hOff₂
  have hMem : ∀ᵐ p : ℝ×ℝ ∂volume.prod ν,p.2 ∈ Ioc (0:ℝ) (Z q).im :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hDom : ∀ᵐ p : ℝ×ℝ ∂volume.prod ν,‖K p‖ ≤ D*W p.1*(1:ℝ) := by
    filter_upwards [hAE₁,hAE₂,hMem] with p h₁ h₂ hp
    have h := mul_le_mul_of_nonneg_left (hq p.1 p.2 ⟨hp.1.le,hp.2⟩ h₁ h₂) (norm_nonneg (deriv S p.1))
    simpa only [K,dysonRadialVerticalCapKernel,norm_mul,norm_dysonConjugateIf,norm_I,mul_one,W,
      one_mul,mul_left_comm,mul_comm,mul_assoc] using h
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) ν := integrable_const 1
  obtain ⟨hI,hN⟩ := integrable_and_integral_norm_le_prod_majorant volume ν hW hOne hMeas hDom
  have hIntOne : ∫ y,(1:ℝ) ∂ν=(Z q).im := by
    change ∫ _y in Ioc (0:ℝ) (Z q).im,(1:ℝ)=_
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (hUpper q).le]
    simp only [sub_zero,smul_eq_mul,mul_one]
  have hNorm : (∫ p,‖K p‖ ∂volume.prod ν) ≤ C*(Z q).im := by simpa only [hIntOne,C] using hN
  refine ⟨hI,hNorm,fun l u hlu => ?_⟩
  let μ := (volume : Measure ℝ).restrict (Ioc l u)
  have hMeasure : μ.prod ν ≤ volume.prod ν := by
    rw [show μ.prod ν=(volume.prod ν).restrict (Ioc l u ×ˢ univ) from Measure.restrict_prod_eq_prod_univ _]
    exact Measure.restrict_le_self
  have hI' : Integrable K (μ.prod ν) := hI.mono_measure hMeasure
  have hEq : (∫ y in (0:ℝ)..(Z q).im,∫ r in l..u,K (r,y))=∫ p,K p ∂μ.prod ν := by
    rw [intervalIntegral.integral_of_le (hUpper q).le]
    simp_rw [intervalIntegral.integral_of_le hlu]
    exact integral_prod_symm K hI' |>.symm
  rw [hEq]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_measure hMeasure (ae_of_all _ fun _ => norm_nonneg _) hI.norm).trans hNorm)

theorem tendsto_dyson_radial_graphProduct_cap_any_cutoffs_zero {n : ℕ}
    (x : Fin n → ℝ) {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ)
    (a b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (offset₁ offset₂ : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=offset₁+(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hSUpper : ∀ r,0 < (S r).im)
    (hSPhase : ∀ r,finiteDysonPhase t a x (S r)=offset₂+((κ*r^2/2:ℝ):ℂ))
    (e f : Bool)
    (hOff₁ : ∀ᵐ r ∂volume,(G₁.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re)
    (hOff₂ : ∀ᵐ r ∂volume,(G₂.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re)
    (l u : Ioi (0:ℝ) → ℝ) (hlu : ∀ q,l q ≤ u q) :
    Tendsto (fun q => ∫ y in (0:ℝ)..(Z q).im,∫ r in l q..u q,
      dysonRadialVerticalCapKernel x t a b (Z q).re G₁ G₂ S e f (r,y)) atTop (𝓝 0) := by
  obtain ⟨C,_,hBound⟩ := exists_dyson_whole_radial_graphProduct_cap_bound x ht hκ a b A hSource
    G₁ G₂ hB₁ hVel₁ hM₁ hB₂ hVel₂ hM₂ offset₁ offset₂ Z hUpper hPhase S hDiff hDeriv hSUpper hSPhase e f hOff₁ hOff₂
  have hHeight := tendsto_shifted_dyson_ascent_height_zero x ht b offset₁ Z hUpper hPhase
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa only [mul_zero] using hHeight.const_mul C)
  filter_upwards [hBound] with q hq
  exact hq.2.2 (l q) (u q) (hlu q)

end
end AggarwalHuang
