import AggarwalHuang.DysonBandDescentGraphPhaseData
import AggarwalHuang.DysonMixedAscentGraphCrossings

namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem VerticalGraph.real_off_conjugateIf (G : VerticalGraph)
    (hRef : ∀ y,G.path (-y)=conj (G.path y)) (z : ℂ)
    (hOff : (G.path z.im).re ≠ z.re) (f : Bool) :
    (G.path (dysonConjugateIf f z).im).re ≠ (dysonConjugateIf f z).re := by
  cases f
  · exact hOff
  · simpa only [dysonConjugateIf,if_true,Complex.conj_im,Complex.conj_re,hRef] using hOff

theorem DysonDescentGraphPhaseData.ae_radial_self_graph_avoidance {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (S : ℝ → ℂ) (hS0 : S 0=stieltjesSpectralPoint u v) (hSU : ∀ r,0 < (S r).im)
    (hSP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (f : Bool) :
    ∀ᵐ r ∂(volume : Measure ℝ),(D.graph.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re := by
  filter_upwards [(finite_singleton (0:ℝ)).countable.ae_notMem (volume : Measure ℝ)] with r hr
  apply D.graph.real_off_conjugateIf D.reflection (S r) _ f
  intro he
  exact hr ((dyson_radial_ascent_graph_re_collision_iff_zero x hv D.graph D.at_saddle
    (fun y hy => (D.phase y hy).2) S hS0 hSU hSP r).mp he)

theorem DysonDescentGraphPhaseData.ae_radial_mixed_graph_avoidance {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ : ℝ} {ht : 0 < t} {hv₁ : 0 < v₁}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hv₂ : 0 < v₂) (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (S : ℝ → ℂ) (hSU : ∀ r,0 < (S r).im)
    (hSP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (f : Bool) :
    ∀ᵐ r ∂(volume : Measure ℝ),(D.graph.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re := by
  have hK : ‖dysonSaddleHessian x u₂ v₂‖/2 ≠ 0 := ne_of_gt (by
    exact div_pos ((dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)) (by norm_num))
  have hFinite := finite_mixed_radial_ascent_graph_crossings x ht hObs hK D.graph
    (fun y hy => (D.phase y hy).1) S hSU
    (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂))
    (fun r => by simpa only [div_mul_eq_mul_div] using hSP r)
  filter_upwards [hFinite.countable.ae_notMem (volume : Measure ℝ)] with r hr
  exact D.graph.real_off_conjugateIf D.reflection (S r) hr f

end
end AggarwalHuang
