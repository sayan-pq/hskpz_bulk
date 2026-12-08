import AggarwalHuang.DysonMorseTubeObservationDifferencePhaseBound
import AggarwalHuang.DysonGraphCountIntegrandContinuity

/-! # A tiny observation change on one canonical descent graph

The graph is fixed throughout.  These estimates do not identify transforms on
different graphs or assert any cancellation of the total covariance correction.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dysonMorse_left_tube_graphCount_observation_difference_bound {m : ℕ}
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
    (hSmall : 8*r ≤ v/400) {c z : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r) :
    ‖dysonGraphCountIntegrand x t a D.graph z-
      dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z‖ ≤
        20000000000*|(a-dysonGraphEdge t x u v)/t| *P^3*Real.log P/r := by
  have hzUpper : 0 < z.im := by
    have h := (Complex.abs_im_le_norm (z-stieltjesSpectralPoint u v)).trans_lt
      (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz)
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at h
    linarith only [(abs_lt.mp h).1,hv]
  have hAvoid : (D.graph.path z.im).re ≠ z.re := by
    intro hEqual
    have hPoint : D.graph.path z.im=z := Complex.ext hEqual (D.graph.im_path _)
    have hPhase := D.phase z.im hzUpper
    rw [hPoint] at hPhase
    have hZero := dysonMorseCoordinate_descent_real_projection_eq_zero x ht hv hMass hc hDirection hz hPhase.1 hPhase.2
    rw [hZero] at hLeft
    linarith only [hLeft,hr]
  let I := fun W z => dysonDescentObservationDifferencePhaseIntegrand x t
    (dysonGraphEdge t x u v) a W (stieltjesSpectralPoint u v) z
  let B := 4320000000*|(a-dysonGraphEdge t x u v)/t| *P^3*Real.log P/r
  have hRate (W : C(Ioi (0:ℝ),ℂ)) (hU : ∀ p,0 < (W p).im)
      (hPh : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (W p)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(p.val:ℂ)) (f : Bool) :
      ‖∫ q in Ioi (0:ℝ),I W (dysonConjugateIf f z) q‖ ≤ B :=
    (dysonMorse_tube_observation_difference_phase_integrable_bound x ht hv hMass k hBand
      hP hN hT hInv hA hAP hX hE hShift hr hScale hSmall hc hDirection hz hLeft hNorm W hU hPh f).2.2
  have hH0 := hRate D.high D.high_upper D.high_phase false
  have hH1 := hRate D.high D.high_upper D.high_phase true
  have hL0 := hRate D.low D.low_upper D.low_phase false
  have hL1 := hRate D.low D.low_upper D.low_phase true
  simp [dysonConjugateIf] at hH0 hH1 hL0 hL1
  have hEq := (D.observation_difference_phase_transfer a z hAvoid).2.2.2.2
  change _=((∫ q in Ioi (0:ℝ),I D.high z q)-(∫ q in Ioi (0:ℝ),I D.low z q))-
    conj ((∫ q in Ioi (0:ℝ),I D.high (conj z) q)-(∫ q in Ioi (0:ℝ),I D.low (conj z) q)) at hEq
  rw [hEq]
  have hFirst := norm_sub_le (∫ q in Ioi (0:ℝ),I D.high z q) (∫ q in Ioi (0:ℝ),I D.low z q)
  have hSecond := norm_sub_le (∫ q in Ioi (0:ℝ),I D.high (conj z) q) (∫ q in Ioi (0:ℝ),I D.low (conj z) q)
  have hTotal := norm_sub_le
    ((∫ q in Ioi (0:ℝ),I D.high z q)-(∫ q in Ioi (0:ℝ),I D.low z q))
    (conj ((∫ q in Ioi (0:ℝ),I D.high (conj z) q)-(∫ q in Ioi (0:ℝ),I D.low (conj z) q)))
  rw [norm_conj] at hTotal
  have hNN : 0 ≤ |(a-dysonGraphEdge t x u v)/t| *P^3*Real.log P/r := by
    have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
    positivity
  have hFour := add_le_add (add_le_add hH0 hL0) (add_le_add hH1 hL1)
  have hTriangle := hTotal.trans ((add_le_add hFirst hSecond).trans hFour)
  apply hTriangle.trans
  calc
    _ = 17280000000*(|(a-dysonGraphEdge t x u v)/t| *P^3*Real.log P/r) := by dsimp only [B];ring
    _ ≤ 20000000000*(|(a-dysonGraphEdge t x u v)/t| *P^3*Real.log P/r) :=
      mul_le_mul_of_nonneg_right (by norm_num) hNN
    _ = _ := by ring

theorem dysonMorse_left_tube_graphCount_observation_difference_tiny_bound {m : ℕ}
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
    (hSmall : 8*r ≤ v/400) {c z : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r) :
    ‖dysonGraphCountIntegrand x t a D.graph z-
      dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z‖ ≤
        2000000*(P^6)⁻¹*Real.log P/r := by
  have hBase := dysonMorse_left_tube_graphCount_observation_difference_bound x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX hE hShift D hr hScale hSmall hc hDirection hz hLeft hNorm
  have hSmallShift := (observation_shift_norm_small ht (by linarith only [hP]) hInv hShift).1
  have hP0 : 0 < P := by linarith only [hP]
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  apply hBase.trans
  calc
    _ ≤ 20000000000*(10000*P^9)⁻¹*P^3*Real.log P/r := by gcongr
    _ = _ := by field_simp;ring


theorem exists_dyson_fixed_graph_tiny_observation_difference_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P a : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹) :
    ∃ D : DysonDescentGraphPhaseData x t u v ht hv hMass,
      ∀ (r : ℝ),0 < r → ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ → 8*r ≤ v/400 →
      ∀ (c z : ℂ),‖c‖=1 → dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ) →
      z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) →
      (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8 →
      ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r →
      ‖dysonGraphCountIntegrand x t a D.graph z-
        dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z‖ ≤
          2000000*(P^6)⁻¹*Real.log P/r := by
  obtain ⟨D⟩ := nonempty_dysonDescentGraphPhaseData_of_band x ht hv hMass k
    (hBand.trans_lt (by norm_num : (1/4:ℝ)<1/2))
  refine ⟨D,?_⟩
  intro r hr hScale hSmall c z hc hDirection hz hLeft hNorm
  exact dysonMorse_left_tube_graphCount_observation_difference_tiny_bound x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX hE hShift D hr hScale hSmall hc hDirection hz hLeft hNorm

end
end AggarwalHuang
