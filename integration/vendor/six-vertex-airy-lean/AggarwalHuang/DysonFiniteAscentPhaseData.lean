import AggarwalHuang.DysonGraphCountDistinctAscentRightCorrection

/-! # Finite actual ascent phase data retain their constructed native arc -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

structure DysonFiniteAscentPhaseData {m : ℕ} (x : Fin (m+1) → ℝ) (t u v : ℝ)
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) where
  curve : C(Ioi (0:ℝ),ℂ)
  upper : ∀ q,0 < (curve q).im
  phase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (curve q)=
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)
  start : ℝ
  finish : ℝ
  start_pos : 0 < start
  order : start ≤ finish

namespace DysonFiniteAscentPhaseData
variable {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ : ℝ}
  {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
  {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}

def arc (D : DysonFiniteAscentPhaseData x t u₁ v₁ ht hv₁ hMass₁) : DysonContourArc D.start D.finish :=
  dysonGlobalAscentArc x ht hv₁ hMass₁ D.curve D.upper D.phase D.start_pos D.order

theorem left_correction_eq
    (D₁ : DysonFiniteAscentPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonFiniteAscentPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflect : ∀ y,G.path (-y)=conj (G.path y))
    (h₁ : ∀ z ∈ D₁.arc.path '' Icc D₁.start D₁.finish,(G.path z.im).re ≠ z.re)
    (h₂ : ∀ z ∈ D₂.arc.path '' Icc D₂.start D₂.finish,(G.path z.im).re ≠ z.re) :
    nativeReflectedBranchCorrectionPair D₁.arc D₂.arc (dysonGraphCountIntegrand x t E G)=
      -nativeReflectedDividedDifferencePair D₁.arc D₂.arc (dysonGraphCountIntegrand x t E G)-
        nativeReflectedEndpointLogPair D₁.arc D₂.arc (dysonGraphCountIntegrand x t E G) := by
  exact (dyson_graph_count_distinct_ascent_reflected_correction_integrable_and_eq x ht hv₁ hv₂ hMass₁ hMass₂ hObs
    D₁.curve D₂.curve D₁.upper D₂.upper D₁.phase D₂.phase D₁.start_pos D₁.order D₂.start_pos D₂.order
    E G hBound hVel hM hReflect (fun q hq => h₁ _ (mem_image_of_mem _ hq))
      (fun q hq => h₂ _ (mem_image_of_mem _ hq))).2.2.2.2

theorem right_correction_eq
    (D₁ : DysonFiniteAscentPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonFiniteAscentPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflect : ∀ y,G.path (-y)=conj (G.path y))
    (h₁ : ∀ z ∈ D₁.arc.path '' Icc D₁.start D₁.finish,(G.path z.im).re ≠ z.re)
    (h₂ : ∀ z ∈ D₂.arc.path '' Icc D₂.start D₂.finish,(G.path z.im).re ≠ z.re) :
    nativeRightReflectedBranchCorrectionPair D₁.arc D₂.arc (dysonGraphCountIntegrand x t E G)=
      -nativeReflectedDividedDifferencePair D₁.arc D₂.arc (dysonGraphCountIntegrand x t E G)-
        nativeRightReflectedEndpointLogPair D₁.arc D₂.arc (dysonGraphCountIntegrand x t E G) := by
  exact (dyson_graph_count_distinct_ascent_right_correction_integrable_and_eq x ht hv₁ hv₂ hMass₁ hMass₂ hObs
    D₁.curve D₂.curve D₁.upper D₂.upper D₁.phase D₂.phase D₁.start_pos D₁.order D₂.start_pos D₂.order
    E G hBound hVel hM hReflect (fun q hq => h₁ _ (mem_image_of_mem _ hq))
      (fun q hq => h₂ _ (mem_image_of_mem _ hq))).2.2.2.2

end DysonFiniteAscentPhaseData
end
end AggarwalHuang
