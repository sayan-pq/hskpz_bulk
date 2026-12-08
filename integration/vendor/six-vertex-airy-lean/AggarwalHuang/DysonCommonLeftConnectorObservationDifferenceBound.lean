import AggarwalHuang.DysonMorseConnectorObservationDifferenceBound
import AggarwalHuang.DysonGraphCountCommonLeft

/-! # The genuine two-graph connector comparison on their proved common left domain -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_common_left_connector_observation_difference_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P r a : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹)
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (G₂ : VerticalGraph) {B₂ M₂ : ℝ}
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hV₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹)
    (hSmall : 8*r ≤ v/400) {c : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (U : DysonContourArc 0 1)
    (hTube : ∀ q ∈ Icc (0:ℝ) 1,
      U.path q ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) ∧
      0 < (U.path q).im ∧ (U.path q).re < (D.graph.path (U.path q).im).re ∧
      (dysonSaddleMorseCoordinate x t u v (U.path q)/c).re ≤ -r/8 ∧
      ‖dysonSaddleMorseCoordinate x t u v (U.path q)‖ ≤ 2*r)
    (hLength : (∫ q in (0:ℝ)..1,‖U.velocity q‖) ≤ 8*r)
    (hOtherLeft : ∀ q ∈ Icc (0:ℝ) 1,(U.path q).re < (G₂.path (U.path q).im).re) :
    let H := fun z => dysonGraphCountIntegrand x t a G₂ z-
      dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z
    IntervalIntegrable (fun q => U.velocity q*H (U.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q*H (U.path q)‖) ≤ 16000000*(P^6)⁻¹*Real.log P ∧
      ‖U.integral H‖ ≤ 16000000*(P^6)⁻¹*Real.log P := by
  intro H
  let F := fun z => dysonGraphCountIntegrand x t a D.graph z-
    dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z
  have hRoot := dysonMorse_left_tube_connector_observation_difference_bound x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX hE hShift D hr hScale hSmall hc hDirection U hTube hLength
  have hEq (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : H (U.path q)=F (U.path q) := by
    dsimp only [H,F]
    rw [dysonGraphCountIntegrand_eq_on_common_left x ht a G₂ D.graph hB₂ hV₂ hM₂ D.bounded_re
      D.velocity_measurable D.velocity_bound (hOtherLeft q hq) (hTube q hq).2.2.1]
  have hI : IntervalIntegrable (fun q => U.velocity q*H (U.path q)) volume 0 1 := hRoot.1.congr (by
    intro q hq
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hq
    change U.velocity q*F (U.path q)=U.velocity q*H (U.path q)
    rw [hEq q ⟨hq.1.le,hq.2⟩])
  have hMassEq : (∫ q in (0:ℝ)..1,‖U.velocity q*H (U.path q)‖)=
      (∫ q in (0:ℝ)..1,‖U.velocity q*F (U.path q)‖) := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hq
    change ‖U.velocity q*H (U.path q)‖=‖U.velocity q*F (U.path q)‖
    rw [hEq q hq]
  have hIntegralEq : U.integral H=U.integral F := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hq
    change U.velocity q*H (U.path q)=U.velocity q*F (U.path q)
    rw [hEq q hq]
  exact ⟨hI,hMassEq.trans_le hRoot.2.1,(congrArg norm hIntegralEq).trans_le hRoot.2.2⟩

end
end AggarwalHuang
