import AggarwalHuang.DysonMorseTubeObservationDifferenceBound

/-! # The fixed-graph observation change along a genuine short left-tube connector -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dysonMorse_left_tube_connector_observation_difference_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P r a : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹)
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹)
    (hSmall : 8*r ≤ v/400) {c : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (U : DysonContourArc 0 1)
    (hTube : ∀ q ∈ Icc (0:ℝ) 1,
      U.path q ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) ∧
      0 < (U.path q).im ∧ (U.path q).re < (D.graph.path (U.path q).im).re ∧
      (dysonSaddleMorseCoordinate x t u v (U.path q)/c).re ≤ -r/8 ∧
      ‖dysonSaddleMorseCoordinate x t u v (U.path q)‖ ≤ 2*r)
    (hLength : (∫ q in (0:ℝ)..1,‖U.velocity q‖) ≤ 8*r) :
    let H := fun z => dysonGraphCountIntegrand x t a D.graph z-
      dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z
    IntervalIntegrable (fun q => U.velocity q*H (U.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖U.velocity q*H (U.path q)‖) ≤ 16000000*(P^6)⁻¹*Real.log P ∧
      ‖U.integral H‖ ≤ 16000000*(P^6)⁻¹*Real.log P := by
  intro H
  let B := 2000000*(P^6)⁻¹*Real.log P/r
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hB : 0 ≤ B := by dsimp only [B];positivity
  have hPoint (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖H (U.path q)‖ ≤ B := by
    have hData := hTube q hq
    exact dysonMorse_left_tube_graphCount_observation_difference_tiny_bound x ht hv hMass k hBand
      hP hN hT hInv hA hAP hX hE hShift D hr hScale hSmall hc hDirection
      hData.1 hData.2.2.2.1 hData.2.2.2.2
  have hCont : ContinuousOn (fun q => H (U.path q)) (Icc (0:ℝ) 1) := by
    intro q hq
    have hData := hTube q hq
    have hFirst := continuousAt_dysonGraphCountIntegrand_upper_of_separated x ht a D.graph
      D.bounded_re D.velocity_measurable D.velocity_bound hData.2.1 (ne_of_gt hData.2.2.1)
    have hSecond := continuousAt_dysonGraphCountIntegrand_upper_of_separated x ht
      (dysonGraphEdge t x u v) D.graph D.bounded_re D.velocity_measurable D.velocity_bound
      hData.2.1 (ne_of_gt hData.2.2.1)
    exact (hFirst.sub hSecond).comp_continuousWithinAt (U.continuousOn_path q hq)
  have hI : IntervalIntegrable (fun q => U.velocity q*H (U.path q)) volume 0 1 :=
    U.intervalIntegrable_velocity.mul_continuousOn (by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hCont)
  have hMass : (∫ q in (0:ℝ)..1,‖U.velocity q*H (U.path q)‖) ≤ 16000000*(P^6)⁻¹*Real.log P := by
    calc
      _ ≤ ∫ q in (0:ℝ)..1,B*‖U.velocity q‖ :=
        intervalIntegral.integral_mono_on (by norm_num) hI.norm
          (U.intervalIntegrable_velocity.norm.const_mul B) (fun q hq => by
            rw [norm_mul]
            simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hPoint q hq) (norm_nonneg (U.velocity q)))
      _ = B*(∫ q in (0:ℝ)..1,‖U.velocity q‖) := intervalIntegral.integral_const_mul _ _
      _ ≤ B*(8*r) := mul_le_mul_of_nonneg_left hLength hB
      _ = _ := by dsimp only [B];field_simp;ring
  exact ⟨hI,hMass,(intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans hMass⟩

end
end AggarwalHuang
