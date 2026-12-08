import AggarwalHuang.DysonDescentGraphSourceReflection
import AggarwalHuang.DysonNegConjugateAscentArc
import AggarwalHuang.DysonMixedAscentTailCuts

/-! # The true oriented radial ascent under reflected sources -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonDescentGraphPhaseData.negConj_reversed_radial_data
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p)
    (hRight : Tendsto (fun p => (S p).re) atTop atTop) :
    let Sm := fun p => -conj (S (-p))
    Differentiable ℝ Sm ∧ Continuous (deriv Sm) ∧ Sm 0=stieltjesSpectralPoint (-u) v ∧
    (∀ p,0 < (Sm p).im) ∧
    (∀ p,finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i) (Sm p)=
      finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u) v) (fun i => -x i)
        (stieltjesSpectralPoint (-u) v)+
        ((‖dysonSaddleHessian (fun i => -x i) (-u) v‖*p^2/2:ℝ):ℂ)) ∧
    (∀ p,(D.negConj.graph.path (Sm p).im).re<(Sm p).re ↔ 0 < p) ∧
    Tendsto (fun p => (Sm p).re) atBot atBot := by
  intro Sm
  have hD (p : ℝ) : HasDerivAt Sm (conj (deriv S (-p))) p := by
    have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p
      ((hS (-p)).hasDerivAt.scomp p (hasDerivAt_neg p))).neg
    simpa only [Sm,Function.comp_def,Pi.neg_def,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,neg_mul,map_neg,neg_neg,neg_smul,one_smul] using h
  have hDiff : Differentiable ℝ Sm := fun p => (hD p).differentiableAt
  have hCont : Continuous (deriv Sm) := by
    rw [show deriv Sm=(fun p => conj (deriv S (-p))) from funext fun p => (hD p).deriv]
    exact Complex.continuous_conj.comp (hSD.comp continuous_neg)
  refine ⟨hDiff,hCont,?_,?_,?_,?_,?_⟩
  · simp only [Sm,neg_zero,hZero,stieltjesSpectralPoint_neg_re]
  · intro p
    simpa only [Sm,Complex.neg_im,Complex.conj_im,neg_neg] using hUpper (-p)
  · intro p
    have hs : 0 < (stieltjesSpectralPoint u v).im := by simpa only [stieltjesSpectralPoint_im] using hv
    dsimp only [Sm]
    rw [dysonGraphEdge_neg_source,stieltjesSpectralPoint_neg_re,
      finiteDysonPhase_neg_conj_source x t _ (hUpper (-p)),finiteDysonPhase_neg_conj_source x t _ hs,
      hPhase,dysonSaddleHessian_neg_source,Complex.norm_conj]
    simp only [map_add,Complex.conj_ofReal,neg_sq]
    ring
  · intro p
    simp only [Sm,DysonDescentGraphPhaseData.negConj_graph,VerticalGraph.negConj_path,
      Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re,neg_lt_neg_iff]
    rcases lt_trichotomy 0 p with hp|rfl|hp
    · have hNot : ¬(D.graph.path (S (-p)).im).re<(S (-p)).re := fun hc => by
        have hn := (hOwnCut (-p)).mp hc
        linarith only [hp,hn]
      have hNe : (D.graph.path (S (-p)).im).re≠(S (-p)).re := by
        intro he
        have hz := (dyson_radial_ascent_graph_re_collision_iff_zero x hv D.graph D.at_saddle
          (fun y hy => (D.phase y hy).2) S hZero hUpper hPhase (-p)).mp he
        linarith only [hp,hz]
      exact iff_of_true (lt_of_le_of_ne (not_lt.mp hNot) hNe.symm) hp
    · simp only [neg_zero,hZero,stieltjesSpectralPoint_im,D.at_saddle,lt_self_iff_false]
    · have hOld := (hOwnCut (-p)).mpr (neg_pos.mpr hp)
      exact iff_of_false (not_lt_of_ge hOld.le) (not_lt_of_ge hp.le)
  · have h := tendsto_neg_atTop_atBot.comp (hRight.comp tendsto_neg_atBot_atTop)
    simpa only [Sm,Function.comp_def,Complex.neg_re,Complex.conj_re] using h

end
end AggarwalHuang
