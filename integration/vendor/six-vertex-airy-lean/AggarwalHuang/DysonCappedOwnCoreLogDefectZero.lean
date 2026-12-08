import AggarwalHuang.DysonOwnIncomingCoreLogDefectZero
import AggarwalHuang.DysonCappedFarRealPhase

/-! # The actual capped own left arm has zero defect on both own open cores -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonRealCappedFarArcPair.own_core_reflected_log_defect_zero {m : ℕ}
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
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(γ.path (S p).im).re < (S p).re ↔ 0 < p)
    (hSource : ∀ i,|x i| ≤ A) {G : VerticalGraph}
    (C : DysonRealCappedFarArcPair S G γ (dysonResidueRadialCutoff x u v P) T)
    (hFar : A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1 ≤ |(S (-T)).re|)
    (hRemote : (S (-T)).re < u-4*dysonResidueRadialCutoff x u v P) :
    ∀ p ∈ Ioo (-dysonResidueRadialCutoff x u v P) (dysonResidueRadialCutoff x u v P),
      nativeReflectedSimplePoleLogDefect C.leftArc (S p)=0 ∧
      nativeReflectedSimplePoleLogDefect C.leftArc (conj (S p))=0 := by
  apply dyson_own_incoming_core_left_far_reflected_log_defect_zero x ht hv hMass k hBand hP
    γ hSaddle hGraph S hS hZero hUpper hPhase hOwnCut (by linarith only [C.order]) C.leftArc
  · intro q hq
    exact (C.left_data q hq).2.2
  · intro q hq
    exact (C.left_data q hq).1
  · exact C.left_end
  · rw [C.left_start,Complex.ofReal_re]
    exact hRemote
  · exact C.left_real_phase_cutoff x ht hv (by linarith only [hP]) hSource S hUpper hPhase hFar

theorem eventually_dyson_capped_own_core_reflected_log_defect_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P A : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (γ : VerticalGraph) (hSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(γ.path (S p).im).re < (S p).re ↔ 0 < p)
    (hSource : ∀ i,|x i| ≤ A)
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot) (G : VerticalGraph) :
    ∀ᶠ T : ℝ in atTop,
      ∀ C : DysonRealCappedFarArcPair S G γ (dysonResidueRadialCutoff x u v P) T,
        ∀ p ∈ Ioo (-dysonResidueRadialCutoff x u v P) (dysonResidueRadialCutoff x u v P),
          nativeReflectedSimplePoleLogDefect C.leftArc (S p)=0 ∧
          nativeReflectedSimplePoleLogDefect C.leftArc (conj (S p))=0 := by
  have hL := hLeft.comp tendsto_neg_atTop_atBot
  filter_upwards [hL.eventually (eventually_le_atBot (-(A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1))),
    hL.eventually (eventually_lt_atBot (u-4*dysonResidueRadialCutoff x u v P))] with T hFar hRemote
  dsimp only [Function.comp_apply] at hFar hRemote
  intro C
  exact C.own_core_reflected_log_defect_zero x ht hv hMass k hBand hP γ hSaddle hGraph
    S hS hZero hUpper hPhase hOwnCut hSource
    (by linarith only [hFar,neg_le_abs ((S (-T)).re)]) hRemote

end
end AggarwalHuang
