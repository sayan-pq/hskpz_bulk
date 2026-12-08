import AggarwalHuang.DysonNearbyCoreArcCountBound
import AggarwalHuang.DysonLeftGraphCountDividedDifferencePair

/-! # The complete count self-pair on a genuine short LEFT connector -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem DysonDescentGraphPhaseData.left_tube_count_self_pair_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P a b : ℝ}
    {ht : 0<t} {hv : 0<v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 8000000 ≤ P)
    (K : DysonContourArc a b) (hab : a≤b)
    (hK : ∀q∈Icc a b,‖K.path q-stieltjesSpectralPoint u v‖ ≤ 12*dysonResidueRadialCutoff x u v P)
    (hLength : (∫q in a..b,‖K.velocity q‖) ≤ 20*dysonResidueRadialCutoff x u v P)
    (hLeft : ∀q∈Icc a b,(K.path q).re<(D.graph.path (K.path q).im).re) :
    ‖nativeReflectedDividedDifferencePair K K
      (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph)‖ ≤ 2000000 := by
  let r := dysonResidueRadialCutoff x u v P
  have hP0 : 0<P := by linarith only [hP]
  have hr : 0<r := (dysonResidueRadialCutoff_properties x u hv hP0).1
  have hHalf := dysonResidueRadialCutoff_half_parameter (u:=u) x hv hP0
  have hHalf' := dysonResidueRadialCutoff_half_parameter (u:=u) x hv (show 0<P/2 by positivity)
  have hQuarter : dysonResidueRadialCutoff x u v (P/4)=4*r := by
    have hParam : P/2/2=P/4 := by ring
    rw [hParam,hHalf] at hHalf'
    calc
      _=2*(2*r) := hHalf'
      _=4*r := by ring
  let c := u+32*r+1
  let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
  have hBound := D.nearby_core_arc_count_self_pair_bound k hBand (P:=P/4)
    (by linarith only [hP]) (c:=c) (by rw [hQuarter];dsimp only [c];linarith only [hr]) K hab
    (fun q hq => by rw [hQuarter];have h:=hK q hq;change _≤12*r at h;linarith only [h])
    (by rw [hQuarter];have h:=hLength;change _≤20*r at h;linarith only [h])
  have hRe (q : ℝ) (hq : q∈Icc a b) : (K.path q).re<c := by
    have h := (Complex.re_le_norm (K.path q-stieltjesSpectralPoint u v)).trans (hK q hq)
    rw [Complex.sub_re,stieltjesSpectralPoint_re] at h
    change _≤12*r at h
    dsimp only [c]
    linarith only [h,hr]
  have hLeftSigned (e : Bool) (q : ℝ) (hq : q∈Icc a b) :
      (dysonConjugateIf e (K.path q)).re<(D.graph.path (dysonConjugateIf e (K.path q)).im).re := by
    cases e <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_im,
      Complex.conj_re,D.reflection] <;> exact hLeft q hq
  let A := fun e : Bool => if e then K.conjugate else K
  have hPath (e : Bool) (q : ℝ) : (A e).path q=dysonConjugateIf e (K.path q) := by cases e <;> rfl
  have hPair (e f : Bool) : nativeDividedDifferencePair (A e) (A f)
      (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph)=
      nativeDividedDifferencePair (A e) (A f) Q := by
    apply nativeDividedDifferencePair_congr_on_paths hab hab
    rintro z ⟨p,hp,rfl⟩ w ⟨q,hq,rfl⟩
    rw [hPath,hPath]
    exact dyson_left_graph_count_dslope_eq_verticalKernel x ht _ c D.graph
      D.bounded_re D.velocity_measurable D.velocity_bound (hLeftSigned e p hp) (hLeftSigned f q hq)
      (by cases e <;> exact hRe p hp) (by cases f <;> exact hRe q hq)
  have hFull : nativeReflectedDividedDifferencePair K K
      (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph)=
      nativeReflectedDividedDifferencePair K K Q := by
    have h00 := hPair false false
    have h01 := hPair false true
    have h10 := hPair true false
    have h11 := hPair true true
    simp only [A,Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
    unfold nativeReflectedDividedDifferencePair
    rw [h00,h01,h10,h11]
  rw [hFull]
  exact hBound.2

end
end AggarwalHuang
