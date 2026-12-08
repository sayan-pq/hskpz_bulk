import AggarwalHuang.DysonBandDescentGraphPhaseData
import AggarwalHuang.DysonPositivePhaseGraphAvoidance

/-! # Reflected ascent poles avoid the actual retained descent graphs -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section

theorem re_dysonConjugateIf (f : Bool) (z : ℂ) : (dysonConjugateIf f z).re=z.re := by
  cases f <;> simp [dysonConjugateIf]

namespace DysonDescentGraphPhaseData
variable {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
  {hMass : dysonHeightMass x u v=t⁻¹}

theorem graph_re_conjugateIf (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (z : ℂ) (f : Bool) :
    (D.graph.path (dysonConjugateIf f z).im).re=(D.graph.path z.im).re := by
  cases f
  · rfl
  · change (D.graph.path (-z.im)).re=(D.graph.path z.im).re
    rw [D.reflection,Complex.conj_re]

theorem ae_avoids_other_ascent (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    {b : ℝ} (hab : dysonGraphEdge t x u v ≠ b)
    (Z : C(Ioi (0:ℝ),ℂ)) (c s : ℂ) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=c+(q.val:ℂ)) (f : Bool) :
    ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioi 0),
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z s q)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z s q)).re := by
  have h := ae_mixed_positive_phase_graph_avoidance x ht hab D.graph
    (fun y hy => (D.phase y hy).1) Z c hUpper hPhase s
  filter_upwards [h] with q hq
  simpa only [D.graph_re_conjugateIf,re_dysonConjugateIf] using hq

theorem ae_avoids_own_ascent (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)) (f : Bool) :
    ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioi 0),
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z s q)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z s q)).re := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  have h := positive_phase_avoids_own_graph x t (dysonGraphEdge t x u v) D.graph
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v))
    (fun y hy => (D.phase y hy).2) Z hUpper hPhase s hq
  simpa only [D.graph_re_conjugateIf,re_dysonConjugateIf] using h

end DysonDescentGraphPhaseData

theorem ae_reflected_positive_phase_pair_ne {n : ℕ} (x : Fin n → ℝ) (t b : ℝ)
    (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ c₂ : ℂ)
    (hUpper₁ : ∀ q,0 < (Z₁ q).im) (hUpper₂ : ∀ q,0 < (Z₂ q).im)
    (hPhase₂ : ∀ q,finiteDysonPhase t b x (Z₂ q)=c₂+(q.val:ℂ)) (f₁ f₂ : Bool) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    ∀ᵐ p ∂μ.prod μ,dysonConjugateIf f₁ (positiveCurveExtension Z₁ s₁ p.1) ≠
      dysonConjugateIf f₂ (positiveCurveExtension Z₂ s₂ p.2) := by
  intro μ
  have hInj : Function.Injective Z₂ := by
    intro q r he
    apply Subtype.ext
    have h := congrArg (finiteDysonPhase t b x) he
    rw [hPhase₂,hPhase₂] at h
    exact Complex.ofReal_injective (add_left_cancel h)
  have hPos : ∀ᵐ q ∂μ,0 < q := ae_restrict_mem measurableSet_Ioi
  have hNe := ae_positiveCurve_pair_ne_of_injective Z₁ Z₂ s₁ s₂ hInj μ μ hPos
  filter_upwards [hNe,Measure.quasiMeasurePreserving_fst.ae hPos,
    Measure.quasiMeasurePreserving_snd.ae hPos] with p hp hp₁ hp₂
  have h₁ : 0 < (positiveCurveExtension Z₁ s₁ p.1).im := by
    rw [positiveCurveExtension_of_pos Z₁ s₁ hp₁]
    exact hUpper₁ _
  have h₂ : 0 < (positiveCurveExtension Z₂ s₂ p.2).im := by
    rw [positiveCurveExtension_of_pos Z₂ s₂ hp₂]
    exact hUpper₂ _
  intro he
  cases f₁ <;> cases f₂
  · exact hp he
  · have hIm := congrArg Complex.im he
    change (positiveCurveExtension Z₁ s₁ p.1).im= -(positiveCurveExtension Z₂ s₂ p.2).im at hIm
    linarith only [h₁,h₂,hIm]
  · have hIm := congrArg Complex.im he
    change -(positiveCurveExtension Z₁ s₁ p.1).im=(positiveCurveExtension Z₂ s₂ p.2).im at hIm
    linarith only [h₁,h₂,hIm]
  · have h := congrArg star he
    exact hp (by simpa [dysonConjugateIf] using h)

end
end AggarwalHuang
