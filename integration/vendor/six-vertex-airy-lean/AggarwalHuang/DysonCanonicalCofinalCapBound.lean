import AggarwalHuang.DysonCanonicalUniformCapBound

/-! # Actual caps vanish along every cofinal family with independently varying core cutoffs -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem tendsto_canonical_dyson_cap_radial_cofinal_cutoffs_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hab : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=offset+(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hSUpper : ∀ r,0 < (S r).im)
    (hSPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (e f : Bool) {α : Type*} (𝓕 : Filter α) (Q : α → Ioi (0:ℝ)) (hQ : Tendsto Q 𝓕 atTop)
    (l u : α → ℝ) (hlu : ∀ q,l q ≤ u q) :
    let F := dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph
    Tendsto (fun q =>
      let cap := (VerticalGraph.vertical (Z (Q q)).re).arc 0 (Z (Q q)).im
      let core := c1DysonContourArc S hDiff hDeriv (l q) (u q)
      (if e then cap.conjugate else cap).integral (fun z₁ => (if f then core.conjugate else core).integral (F z₁))) 𝓕 (𝓝 0) ∧
    Tendsto (fun q =>
      let cap := (VerticalGraph.vertical (Z (Q q)).re).arc 0 (Z (Q q)).im
      let core := c1DysonContourArc S hDiff hDeriv (l q) (u q)
      (if f then core.conjugate else core).integral (fun z₂ => (if e then cap.conjugate else cap).integral (fun z₁ => F z₁ z₂))) 𝓕 (𝓝 0) := by
  intro F
  obtain ⟨C,_,hUniform⟩ := exists_canonical_dyson_cap_radial_uniform_height_bound x ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ hab A hSource offset Z hUpper hPhase S hDiff hDeriv hSUpper hSPhase e f
  have hHeight := (tendsto_shifted_dyson_ascent_height_zero x ht (dysonGraphEdge t x u₂ v₂) offset Z hUpper hPhase).comp hQ
  have hLimit : Tendsto (fun q => C*(Z (Q q)).im) 𝓕 (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using hHeight.const_mul C
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
    filter_upwards [hQ.eventually hUniform] with q hq
    exact (hq (l q) (u q) (hlu q)).1
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
    filter_upwards [hQ.eventually hUniform] with q hq
    exact (hq (l q) (u q) (hlu q)).2

end
end AggarwalHuang
