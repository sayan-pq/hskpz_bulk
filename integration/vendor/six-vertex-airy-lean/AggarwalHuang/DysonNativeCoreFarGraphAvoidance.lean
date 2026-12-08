import AggarwalHuang.DysonRadialCoreGraphAvoidance
import AggarwalHuang.DysonDescentGraphPhaseDataAvoidance

/-! # Actual reflected native cores and far phase poles avoid the descent graph -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem DysonDescentGraphPhaseData.ae_radial_self_graph_avoidance_of_positive_phase
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (f : Bool) :
    ∀ᵐ r ∂(volume : Measure ℝ),
      (D.graph.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re := by
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  filter_upwards [(finite_singleton (0:ℝ)).countable.ae_notMem (volume : Measure ℝ)] with r hr
  apply D.graph.real_off_conjugateIf D.reflection (S r) _ f
  intro hEq
  have hPoint : D.graph.path (S r).im=S r := Complex.ext hEq (D.graph.im_path _)
  have hBound := (D.phase (S r).im (hUpper r)).2
  rw [hPoint,hPhase,Complex.add_re,Complex.ofReal_re] at hBound
  have hrNe : r ≠ 0 := fun h => hr (mem_singleton_iff.mpr h)
  have hPositive : 0 < ‖dysonSaddleHessian x u v‖*r^2/2 :=
    div_pos (mul_pos hH (sq_pos_of_ne_zero hrNe)) (by norm_num)
  linarith only [hBound,hPositive]

theorem ae_nativeCurve_positivePhase_pair_ne {n : ℕ} (x : Fin n → ℝ) (t b : ℝ)
    (S : ℝ → ℂ) (hS : Measurable S) (Z : C(Ioi (0:ℝ),ℂ)) (s c : ℂ)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=c+(q.val:ℂ))
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] [NullSingletonClass ν]
    (hPositive : ∀ᵐ q ∂ν,0 < q) (e f : Bool) :
    ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,dysonConjugateIf e (S p.1) ≠
      dysonConjugateIf f (positiveCurveExtension Z s p.2) := by
  have hInj : Function.Injective Z := by
    intro q r h
    apply Subtype.ext
    have hP := congrArg (finiteDysonPhase t b x) h
    rw [hPhase,hPhase] at hP
    exact Complex.ofReal_injective (add_left_cancel hP)
  let U := fun q => dysonConjugateIf e (S q)
  let V := fun q => dysonConjugateIf f (positiveCurveExtension Z s q)
  let E := {p : ℝ×ℝ | 0 < p.2 ∧ U p.1=V p.2}
  have hU : Measurable U := (continuous_dysonConjugateIf e).measurable.comp hS
  have hV : Measurable V := (continuous_dysonConjugateIf f).measurable.comp
    (measurable_positiveComplexCurveExtension Z s)
  have hE : MeasurableSet E := (measurableSet_lt (f := fun _ : ℝ × ℝ => (0 : ℝ)) measurable_const measurable_snd).inter
    (measurableSet_eq_fun (hU.comp measurable_fst) (hV.comp measurable_snd))
  have hNull : (μ.prod ν) E=0 := by
    apply (Measure.measure_prod_null hE).mpr
    apply ae_of_all
    intro r
    have hFiber : {q : ℝ | 0 < q ∧ V q=U r}.Subsingleton := by
      intro q hq p hp
      have hRef : dysonConjugateIf f (Z ⟨q,hq.1⟩)=dysonConjugateIf f (Z ⟨p,hp.1⟩) := by
        simpa only [V,positiveCurveExtension_of_pos Z s hq.1,positiveCurveExtension_of_pos Z s hp.1] using hq.2.trans hp.2.symm
      have hPoints : Z ⟨q,hq.1⟩=Z ⟨p,hp.1⟩ := by
        cases f
        · exact hRef
        · have h := congrArg star hRef
          simpa [dysonConjugateIf] using h
      exact congrArg Subtype.val (hInj hPoints)
    have hSub : (Prod.mk r) ⁻¹' E ⊆ {q : ℝ | 0 < q ∧ V q=U r} :=
      fun q hq => ⟨hq.1,hq.2.symm⟩
    exact measure_mono_null hSub (hFiber.countable.measure_zero ν)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull,
    Measure.quasiMeasurePreserving_snd.ae hPositive] with p hp hPos
  exact fun h => hp ⟨hPos,h⟩

theorem DysonDescentGraphPhaseData.ae_native_core_far_graph_avoidance
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v r Q b : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (hQ : 0 < Q)
    (hObs : dysonGraphEdge t x u v ≠ b)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ s,0 < (S s).im)
    (hPhase : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u v) x (S s)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*s^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (sZ cZ : ℂ) (hZU : ∀ q,0 < (Z q).im)
    (hZP : ∀ q,finiteDysonPhase t b x (Z q)=cZ+(q.val:ℂ)) (e f : Bool) :
    let μ := ((volume : Measure ℝ).restrict (Icc (-r) r)).prod (volume.restrict (Ioi Q))
    ∀ᵐ p : ℝ×ℝ ∂μ,
      ((D.graph.path (dysonConjugateIf e (S p.1)).im).re ≠ (dysonConjugateIf e (S p.1)).re) ∧
      ((D.graph.path (dysonConjugateIf f (positiveCurveExtension Z sZ p.2)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z sZ p.2)).re) ∧
      dysonConjugateIf e (S p.1) ≠ dysonConjugateIf f (positiveCurveExtension Z sZ p.2) := by
  intro μ
  have hCore := ae_restrict_of_ae (s:=Icc (-r) r)
    (D.ae_radial_self_graph_avoidance_of_positive_phase S hUpper hPhase e)
  have hFar₀ := D.ae_avoids_other_ascent hObs Z cZ sZ hZU hZP f
  have hFar : ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioi Q),
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z sZ q)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z sZ q)).re :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hq => hQ.trans hq) hFar₀
  have hPos : ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioi Q),0 < q :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ hq => hQ.trans hq)
  have hPair := ae_nativeCurve_positivePhase_pair_ne x t b S hS.measurable Z sZ cZ hZP
    ((volume : Measure ℝ).restrict (Icc (-r) r)) (volume.restrict (Ioi Q)) hPos e f
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hCore,
    Measure.quasiMeasurePreserving_snd.ae hFar,hPair] with p hC hF hN
  exact ⟨hC,hF,hN⟩

end
end AggarwalHuang
