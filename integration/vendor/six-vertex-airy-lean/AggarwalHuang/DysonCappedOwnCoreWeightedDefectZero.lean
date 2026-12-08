import AggarwalHuang.DysonCappedOwnCoreLogDefectZero
import AggarwalHuang.DysonNativeInteriorZero

/-! # Actual own-core weighted defect integrals vanish with genuine integrability -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

theorem DysonRealCappedFarArcPair.own_core_weighted_reflected_defect_integral_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P T A : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (γ : VerticalGraph) (hSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(γ.path (S p).im).re < (S p).re ↔ 0 < p)
    (hSource : ∀ i,|x i| ≤ A) {G : VerticalGraph}
    (C : DysonRealCappedFarArcPair S G γ (dysonResidueRadialCutoff x u v P) T)
    (hFar : A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1 ≤ |(S (-T)).re|)
    (hRemote : (S (-T)).re < u-4*dysonResidueRadialCutoff x u v P) (H : ℂ → ℂ) :
    let r := dysonResidueRadialCutoff x u v P
    let K := c1DysonContourArc S hDiff hVel (-r) r
    IntervalIntegrable (fun p => K.velocity p*(H (K.path p)*
      nativeReflectedSimplePoleLogDefect C.leftArc (K.path p))) volume (-r) r ∧
    K.integral (fun z => H z*nativeReflectedSimplePoleLogDefect C.leftArc z)=0 ∧
    IntervalIntegrable (fun p => K.conjugate.velocity p*(H (K.conjugate.path p)*
      nativeReflectedSimplePoleLogDefect C.leftArc (K.conjugate.path p))) volume (-r) r ∧
    K.conjugate.integral (fun z => H z*nativeReflectedSimplePoleLogDefect C.leftArc z)=0 := by
  intro r K
  have hr := (dysonResidueRadialCutoff_properties x u hv (show 0 < P by linarith only [hP])).1
  have hOrder : -r ≤ r := by change -dysonResidueRadialCutoff x u v P ≤ dysonResidueRadialCutoff x u v P;linarith only [hr]
  have hZero := C.own_core_reflected_log_defect_zero x ht hv hMass k hBand hP γ hSaddle hGraph
    S hDiff.continuous hZero hUpper hPhase hOwnCut hSource hFar hRemote
  have hU := K.integrable_integral_zero_of_interior_zero hOrder
    (fun z => H z*nativeReflectedSimplePoleLogDefect C.leftArc z) (by
      intro p hp
      change H (S p)*nativeReflectedSimplePoleLogDefect C.leftArc (S p)=0
      rw [(hZero p hp).1,mul_zero])
  have hL := K.conjugate.integrable_integral_zero_of_interior_zero hOrder
    (fun z => H z*nativeReflectedSimplePoleLogDefect C.leftArc z) (by
      intro p hp
      change H (conj (S p))*nativeReflectedSimplePoleLogDefect C.leftArc (conj (S p))=0
      rw [(hZero p hp).2,mul_zero])
  exact ⟨hU.1,hU.2,hL.1,hL.2⟩

end
end AggarwalHuang
