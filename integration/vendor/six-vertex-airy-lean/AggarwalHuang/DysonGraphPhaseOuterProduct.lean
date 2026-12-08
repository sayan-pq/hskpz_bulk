import AggarwalHuang.DysonDescentGraphPhaseDataAvoidance
import AggarwalHuang.DysonExpandedPhaseProductHalfPhaseWindow

/-! # The true whole-graph product equals its four-sheet phase expansion -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section

def dysonGraphPhaseOuterProduct {n : ℕ} (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (G₁ G₂ : VerticalGraph) (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (f₁ f₂ : Bool) (p : ℝ×ℝ) : ℂ :=
  let z₁ := dysonConjugateIf f₁ (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1)
  let z₂ := dysonConjugateIf f₂ (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2)
  dysonAscentPhasePairFactor x t u₁ v₁ u₂ v₂ Z₁ Z₂ f₁ f₂ p*
    (∫ y,G₁.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u₁ v₁) (G₁.path y)/((G₁.path y-z₁)*(G₁.path y-z₂))))*
    (∫ y,G₂.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u₂ v₂) (G₂.path y)/((G₂.path y-z₁)*(G₂.path y-z₂))))

theorem dyson_graph_phase_outer_product_eq_expanded_ae {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hab : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (hZ₁ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₂ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (f₁ f₂ : Bool) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    dysonGraphPhaseOuterProduct x t u₁ v₁ u₂ v₂ D₁.graph D₂.graph Z₁ Z₂ f₁ f₂ =ᵐ[μ.prod μ]
      dysonExpandedPhaseOuterProduct x t u₁ v₁ u₂ v₂ D₁.sheet D₂.sheet Z₁ Z₂ f₁ f₂ := by
  intro μ
  have hA₁ := D₁.ae_avoids_other_ascent hab Z₁
    (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂))
    (stieltjesSpectralPoint u₂ v₂) hZU₁ hZ₁ f₁
  have hA₂ := D₁.ae_avoids_own_ascent Z₂ (stieltjesSpectralPoint u₁ v₁) hZU₂ hZ₂ f₂
  have hB₁ := D₂.ae_avoids_own_ascent Z₁ (stieltjesSpectralPoint u₂ v₂) hZU₁ hZ₁ f₁
  have hB₂ := D₂.ae_avoids_other_ascent hab.symm Z₂
    (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁))
    (stieltjesSpectralPoint u₁ v₁) hZU₂ hZ₂ f₂
  have hNe := ae_reflected_positive_phase_pair_ne x t (dysonGraphEdge t x u₁ v₁) Z₁ Z₂
    (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)
    (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)) hZU₁ hZU₂ hZ₂ f₁ f₂
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA₁,Measure.quasiMeasurePreserving_snd.ae hA₂,
    Measure.quasiMeasurePreserving_fst.ae hB₁,Measure.quasiMeasurePreserving_snd.ae hB₂,hNe] with p hA₁ hA₂ hB₁ hB₂ hNe
  have hA := D₁.twoPole_phase_expansion
    (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1)
    (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2) f₁ f₂ hA₁ hA₂ hNe
  have hB := D₂.twoPole_phase_expansion
    (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1)
    (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2) f₁ f₂ hB₁ hB₂ hNe
  dsimp only [dysonGraphPhaseOuterProduct,dysonExpandedPhaseOuterProduct]
  rw [hA,hB]
  rfl

end
end AggarwalHuang
