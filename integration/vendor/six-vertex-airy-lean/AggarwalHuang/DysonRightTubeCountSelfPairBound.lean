import AggarwalHuang.DysonLeftTubeCountSelfPairBound
import AggarwalHuang.DysonDescentGraphSourceReflection
import AggarwalHuang.DysonRightGraphCountFourEndpointPolarization
import AggarwalHuang.DysonNegConjugatePhaseCurve
import AggarwalHuang.DysonNegConjugateAscentArc

/-! # The true RIGHT connector self-pair has the same bound under source reflection -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem DysonDescentGraphPhaseData.right_tube_count_self_pair_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P a b A : ℝ}
    {ht : 0<t} {hv : 0<v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 8000000 ≤ P) (hX : ∀i,|x i|≤A)
    (K : DysonContourArc a b) (hab : a≤b)
    (hK : ∀q∈Icc a b,‖K.path q-stieltjesSpectralPoint u v‖ ≤ 12*dysonResidueRadialCutoff x u v P)
    (hLength : (∫q in a..b,‖K.velocity q‖) ≤ 20*dysonResidueRadialCutoff x u v P)
    (hRight : ∀q∈Icc a b,(D.graph.path (K.path q).im).re<(K.path q).re) :
    ‖nativeReflectedDividedDifferencePair K K
      (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph)‖ ≤ 2000000 := by
  have hBandN := dyson_saddle_quarter_band_neg_source x ht hv hMass hX k hBand
  have hRadial : dysonResidueRadialCutoff (fun i=> -x i) (-u) v P=dysonResidueRadialCutoff x u v P := by
    simp only [dysonResidueRadialCutoff,dysonSaddleHessian_neg_source,Complex.norm_conj]
  have hKN (q : ℝ) (hq : q∈Icc a b) :
      ‖K.negConj.path q-stieltjesSpectralPoint (-u) v‖ ≤
        12*dysonResidueRadialCutoff (fun i=> -x i) (-u) v P := by
    rw [hRadial]
    have hEq : K.negConj.path q-stieltjesSpectralPoint (-u) v=
        -conj (K.path q-stieltjesSpectralPoint u v) := by
      simp only [DysonContourArc.negConj_path,stieltjesSpectralPoint_neg_re,map_sub]
      ring
    simpa only [hEq,norm_neg,Complex.norm_conj] using hK q hq
  have hLN : (∫q in a..b,‖K.negConj.velocity q‖) ≤
      20*dysonResidueRadialCutoff (fun i=> -x i) (-u) v P := by
    simpa only [hRadial,DysonContourArc.negConj_velocity,norm_neg,Complex.norm_conj] using hLength
  have hLeft (q : ℝ) (hq : q∈Icc a b) :
      (K.negConj.path q).re<(D.negConj.graph.path (K.negConj.path q).im).re := by
    simp only [DysonContourArc.negConj_path,DysonDescentGraphPhaseData.negConj_graph,
      VerticalGraph.negConj_path,Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im,neg_neg]
    exact neg_lt_neg (hRight q hq)
  have h := D.negConj.left_tube_count_self_pair_bound ((m+1)-(k+1)) hBandN hP K.negConj hab hKN hLN hLeft
  have hMirror := nativeReflectedDividedDifferencePair_negConj_graphCount x ht
    (dysonGraphEdge t x u v) D.graph D.bounded_re D.velocity_measurable D.velocity_bound D.reflection
    hab hab K K (by rintro z ⟨q,hq,rfl⟩;exact (hRight q hq).ne)
    (by rintro z ⟨q,hq,rfl⟩;exact (hRight q hq).ne)
  rw [DysonDescentGraphPhaseData.negConj_graph,dysonGraphEdge_neg_source] at h
  rw [hMirror,Complex.norm_conj] at h
  exact h

end
end AggarwalHuang
