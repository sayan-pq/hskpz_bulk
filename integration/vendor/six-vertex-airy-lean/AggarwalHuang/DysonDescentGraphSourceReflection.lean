import AggarwalHuang.DysonDescentGraphLocalMorse
import AggarwalHuang.DysonBoundedDescentGraphMetadata

/-! # Exact source reflection of constructed descent graphs and their canonical height paths -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000

namespace DysonDescentGraphPhaseData
variable {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
  {hMass : dysonHeightMass x u v=t⁻¹}

def negConj (D : DysonDescentGraphPhaseData x t u v ht hv hMass) :
    DysonDescentGraphPhaseData (fun i => -x i) t (-u) v ht hv
      (by rw [dysonHeightMass_neg_source];exact hMass) := by
  let xn := fun i => -x i
  have hMassN : dysonHeightMass xn (-u) v=t⁻¹ := by rw [dysonHeightMass_neg_source];exact hMass
  let WH := negConjugatePhaseCurve D.high
  let WL := negConjugatePhaseCurve D.low
  let M := D.capMetadata.negConj hv
  have hPoint : stieltjesSpectralPoint (-u) v= -conj (stieltjesSpectralPoint u v) := by
    simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hs : 0 < (stieltjesSpectralPoint u v).im := by simpa only [stieltjesSpectralPoint_im] using hv
  have hHU : ∀ q,0 < (WH q).im := negConjugatePhaseCurve_upper D.high D.high_upper
  have hLU : ∀ q,0 < (WL q).im := negConjugatePhaseCurve_upper D.low D.low_upper
  have hPhase (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
      (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ)) :
      ∀ q,finiteDysonPhase t (dysonGraphEdge t xn (-u) v) xn (negConjugatePhaseCurve W q)=
        finiteDysonPhase t (dysonGraphEdge t xn (-u) v) xn (stieltjesSpectralPoint (-u) v)-(q.val:ℂ) := by
    have h := negConjugatePhaseCurve_phase x t (dysonGraphEdge t x u v) (-1) hs W hWU
      (fun q => by simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hWP q)
    intro q
    simpa only [xn,dysonGraphEdge_neg_source,hPoint,neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using h q
  have hHP := hPhase D.high D.high_upper D.high_phase
  have hLP := hPhase D.low D.low_upper D.low_phase
  have hHE : Tendsto WH (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint (-u) v)) := by
    simpa only [hPoint] using negConjugatePhaseCurve_endpoint D.high D.high_endpoint
  have hLE : Tendsto WL (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint (-u) v)) := by
    simpa only [hPoint] using negConjugatePhaseCurve_endpoint D.low D.low_endpoint
  have hHH : Tendsto (fun q => (WH q).im) atTop atTop := by
    simpa only [WH,negConjugatePhaseCurve,ContinuousMap.coe_mk,Complex.neg_im,Complex.conj_im,neg_neg] using D.high_height
  have hLH : Tendsto (fun q => (WL q).im) atTop (𝓝 0) := by
    simpa only [WL,negConjugatePhaseCurve,ContinuousMap.coe_mk,Complex.neg_im,Complex.conj_im,neg_neg] using D.low_height
  have hLJ (q : Ioi (0:ℝ)) : t⁻¹ < dysonHeightMass xn (WL q).re (WL q).im := by
    simpa only [xn,WL,negConjugatePhaseCurve,ContinuousMap.coe_mk,Complex.neg_re,Complex.conj_re,
      Complex.neg_im,Complex.conj_im,neg_neg,dysonHeightMass_neg_source] using D.low_mass q
  refine {
    high := WH,low := WL,high_upper := hHU,high_phase := hHP,high_endpoint := hHE,high_height := hHH
    low_upper := hLU,low_phase := hLP,low_endpoint := hLE,low_mass := hLJ,low_height := hLH
    graph := D.graph.negConj,realBound := D.realBound,velocityBound := D.velocityBound
    realBound_pos := D.realBound_pos,velocityBound_pos := D.velocityBound_pos
    bounded_re := M.bounded_re,velocity_measurable := M.velocity_measurable,velocity_bound := M.velocity_bound
    reflection := M.reflection,phase := M.phase
    at_saddle := ?_,at_source := ?_,velocity_reflection := ?_,high_path := ?_,low_path := ?_ }
  · rw [VerticalGraph.negConj_path,D.at_saddle,←hPoint]
  · obtain ⟨i,hi⟩ := D.at_source
    exact ⟨i,by rw [VerticalGraph.negConj_path,hi];simp only [Complex.conj_ofReal,Complex.ofReal_neg]⟩
  · intro y hy
    simp only [VerticalGraph.negConj_velocity,D.velocity_reflection y hy,map_neg,Complex.conj_conj,neg_neg]
  · let H := dyson_high_descent_height_data xn ht hv hMassN WH hHU hHP hHE hHH
    change EqOn D.graph.negConj.path (positiveHeightCurvePath WH H.1 H.2.1 hHH (stieltjesSpectralPoint (-u) v)) (Ioi v)
    intro y hy
    let q := (positiveHeightOrderIso WH H.1 H.2.1 hHH).symm ⟨y,hy⟩
    have hHeight : (WH q).im=y := congrArg Subtype.val
      ((positiveHeightOrderIso WH H.1 H.2.1 hHH).apply_symm_apply ⟨y,hy⟩)
    have hOldHeight : (D.high q).im=y := by
      simpa only [WH,negConjugatePhaseCurve,ContinuousMap.coe_mk,Complex.neg_im,Complex.conj_im,neg_neg] using hHeight
    have hOld := D.graph_path_high_height q
    rw [hOldHeight] at hOld
    change D.graph.negConj.path y=positiveHeightCurvePath WH H.1 H.2.1 hHH (stieltjesSpectralPoint (-u) v) y
    rw [positiveHeightCurvePath_of_gt WH H.1 H.2.1 hHH _ hy,VerticalGraph.negConj_path,hOld]
    rfl
  · let L := dyson_low_descent_height_data xn ht hv hMassN WL hLU hLP hLE hLJ
    change EqOn D.graph.negConj.path (lowerHeightCurvePath WL L.1 L.2.1 hLH (stieltjesSpectralPoint (-u) v)) (Ioo 0 v)
    intro y hy
    let q := (lowerHeightOrderIso WL L.1 L.2.1 hLH).symm ⟨y,hy⟩
    have hHeight : (WL q).im=y := congrArg Subtype.val
      ((lowerHeightOrderIso WL L.1 L.2.1 hLH).apply_symm_apply ⟨y,hy⟩)
    have hOldHeight : (D.low q).im=y := by
      simpa only [WL,negConjugatePhaseCurve,ContinuousMap.coe_mk,Complex.neg_im,Complex.conj_im,neg_neg] using hHeight
    have hOld := D.graph_path_low_height q
    rw [hOldHeight] at hOld
    change D.graph.negConj.path y=lowerHeightCurvePath WL L.1 L.2.1 hLH (stieltjesSpectralPoint (-u) v) y
    rw [lowerHeightCurvePath_of_mem WL L.1 L.2.1 hLH _ hy,VerticalGraph.negConj_path,hOld]
    rfl

@[simp] theorem negConj_graph (D : DysonDescentGraphPhaseData x t u v ht hv hMass) :
    D.negConj.graph=D.graph.negConj := rfl

@[simp] theorem negConj_high (D : DysonDescentGraphPhaseData x t u v ht hv hMass) :
    D.negConj.high=negConjugatePhaseCurve D.high := rfl

@[simp] theorem negConj_low (D : DysonDescentGraphPhaseData x t u v ht hv hMass) :
    D.negConj.low=negConjugatePhaseCurve D.low := rfl

end DysonDescentGraphPhaseData
end
end AggarwalHuang
