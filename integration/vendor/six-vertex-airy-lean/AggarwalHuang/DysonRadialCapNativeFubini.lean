import AggarwalHuang.DysonCanonicalGraphProductCaps

/-! # Genuine graph-product cap integrability justifies both native contour orders -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_core_cap_native_integral_eq {n : ℕ} (x : Fin n → ℝ)
    (t a b U h l u : ℝ) (G₁ G₂ : VerticalGraph) (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) (e f : Bool) :
    let cap := (VerticalGraph.vertical U).arc 0 h
    let core := c1DysonContourArc S hDiff hDeriv l u
    (if f then core.conjugate else core).integral (fun z₂ =>
      (if e then cap.conjugate else cap).integral (fun z₁ =>
        dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂))=
      ∫ r in l..u,∫ y in (0:ℝ)..h,dysonRadialVerticalCapKernel x t a b U G₁ G₂ S e f (r,y) := by
  intro cap core
  cases e <;> cases f <;> simp only [cap,core,DysonContourArc.integral,DysonContourArc.conjugate,
    VerticalGraph.arc,VerticalGraph.vertical,c1DysonContourArc,dysonRadialVerticalCapKernel,dysonConjugateIf,
    Bool.false_eq_true,↓reduceIte]
  all_goals
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    ring

theorem dyson_radial_cap_native_integral_swap_of_integrable {n : ℕ} (x : Fin n → ℝ)
    (t a b U h l u : ℝ) (G₁ G₂ : VerticalGraph) (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) (e f : Bool)
    (hh : 0 ≤ h) (hlu : l ≤ u)
    (hI : Integrable (dysonRadialVerticalCapKernel x t a b U G₁ G₂ S e f)
      (volume.prod (volume.restrict (Ioc (0:ℝ) h)))) :
    let cap := (VerticalGraph.vertical U).arc 0 h
    let core := c1DysonContourArc S hDiff hDeriv l u
    (if e then cap.conjugate else cap).integral (fun z₁ =>
      (if f then core.conjugate else core).integral (fun z₂ =>
        dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂))=
    (if f then core.conjugate else core).integral (fun z₂ =>
      (if e then cap.conjugate else cap).integral (fun z₁ =>
        dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂)) := by
  dsimp only
  rw [dyson_radial_cap_native_integral_eq,dyson_core_cap_native_integral_eq]
  simp_rw [intervalIntegral.integral_of_le hh,intervalIntegral.integral_of_le hlu]
  have hRestr := hI.mono_measure (show
      ((volume : Measure ℝ).restrict (Ioc l u)).prod (volume.restrict (Ioc (0:ℝ) h)) ≤
        volume.prod (volume.restrict (Ioc (0:ℝ) h)) by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self)
  exact (integral_integral_swap (f := fun (r y : ℝ) => dysonRadialVerticalCapKernel x t a b U G₁ G₂ S e f (r,y)) hRestr).symm

theorem tendsto_dyson_radial_graphProduct_inner_cap_any_cutoffs_zero {n : ℕ}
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
    Tendsto (fun q => ∫ r in l q..u q,∫ y in (0:ℝ)..(Z q).im,
      dysonRadialVerticalCapKernel x t a b (Z q).re G₁ G₂ S e f (r,y)) atTop (𝓝 0) := by
  have hLimit := tendsto_dyson_radial_graphProduct_cap_any_cutoffs_zero x ht hκ a b A hSource
    G₁ G₂ hB₁ hVel₁ hM₁ hB₂ hVel₂ hM₂ offset₁ offset₂ Z hUpper hPhase S hDiff hDeriv hSUpper hSPhase e f hOff₁ hOff₂ l u hlu
  obtain ⟨_,_,hBound⟩ := exists_dyson_whole_radial_graphProduct_cap_bound x ht hκ a b A hSource
    G₁ G₂ hB₁ hVel₁ hM₁ hB₂ hVel₂ hM₂ offset₁ offset₂ Z hUpper hPhase S hDiff hDeriv hSUpper hSPhase e f hOff₁ hOff₂
  apply hLimit.congr'
  filter_upwards [hBound] with q hq
  simp_rw [intervalIntegral.integral_of_le (hUpper q).le,intervalIntegral.integral_of_le (hlu q)]
  have hRestr := hq.1.mono_measure (show
      ((volume : Measure ℝ).restrict (Ioc (l q) (u q))).prod (volume.restrict (Ioc (0:ℝ) (Z q).im)) ≤
        volume.prod (volume.restrict (Ioc (0:ℝ) (Z q).im)) by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self)
  exact (integral_integral_swap (f := fun (r y : ℝ) => dysonRadialVerticalCapKernel x t a b (Z q).re G₁ G₂ S e f (r,y)) hRestr).symm

end
end AggarwalHuang
