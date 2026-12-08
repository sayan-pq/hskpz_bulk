import AggarwalHuang.DysonCappedOwnCoreLogDefectZero
import AggarwalHuang.DysonAscentLargeEndpointLogGeometry
import AggarwalHuang.DysonSameAscentHalfHeightGeometry
import AggarwalHuang.DysonReflectedPoleSubarcs
import AggarwalHuang.DysonNegativeRadialCauchyBound
import AggarwalHuang.ReflectedEndpointComplexLogBound
import AggarwalHuang.DysonBandDescentGraphPhaseData

/-! # Source bounds at the half-cutoff anchor of the incoming contour -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem DysonDescentGraphPhaseData.capped_left_reflected_pole_half_cutoff_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v A P T : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwn : ∀ p, (D.graph.path (S p).im).re < (S p).re ↔ 0 < p)
    {G : VerticalGraph} (C : DysonRealCappedFarArcPair S G D.graph (dysonResidueRadialCutoff x u v P) T)
    (hFar : A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1 ≤ |(S (-T)).re|)
    (hRemote : (S (-T)).re < u-4*dysonResidueRadialCutoff x u v P) :
    let r := dysonResidueRadialCutoff x u v P
    ‖nativeReflectedPoleIntegral C.leftArc (S (-r/2))‖ ≤
      4*(Real.log 768+7*Real.log P)+2*Real.log 2+2060 := by
  intro r
  let E := dysonGraphEdge t x u v
  let Φ := finiteDysonPhase t E x
  let w := S (-r/2)
  let z := S (-r)
  let ε := (P^2)⁻¹
  let q := ε/4
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hrPhase⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=ε at hrPhase
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := (inverse_square_phase_cutoff_mem (by linarith only [hP])).2
  have hq : 0 < q := by dsimp only [q]; positivity
  have hqε : q ≤ ε := by dsimp only [q]; linarith only [hε]
  have hwPhase : Φ w=Φ (stieltjesSpectralPoint u v)+(q:ℂ) := by
    have hq' : ‖dysonSaddleHessian x u v‖*(-r/2)^2/2=q := by
      dsimp only [q]
      nlinarith only [hrPhase]
    simpa only [Φ,E,w,hq'] using hPhase (-r/2)
  have hzPhase : Φ z=Φ (stieltjesSpectralPoint u v)+(ε:ℂ) := by
    simpa only [Φ,E,z,neg_sq,hrPhase] using hPhase (-r)
  have hBand' := hBand.trans_lt (by norm_num : (1/4:ℝ) < 1/2)
  have hHeight {p : ℝ} {y : ℂ} (hp : 0 < p) (hy : 0 < y.im)
      (hΦ : Φ y=Φ (stieltjesSpectralPoint u v)+(p:ℂ)) :
      Real.sqrt t/8*Real.exp (-4*p) ≤ y.im := by
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] :
      Real.sqrt t/8 ≤ Real.sqrt t/4) (Real.exp_pos _).le).trans
        (dyson_ascent_point_height_lower_bound x ht hv hMass k hBand' hp hy hΦ)
  have hCritical : dysonCriticalPhase x ht E=Φ (stieltjesSpectralPoint u v) :=
    dysonCriticalPhase_eq_mass_saddle x ht hv hMass rfl
  have hGap : ε/2 ≤ ‖Φ z-Φ w‖ := by
    rw [hzPhase,hwPhase,show Φ (stieltjesSpectralPoint u v)+(ε:ℂ)-
      (Φ (stieltjesSpectralPoint u v)+(q:ℂ))=((ε-q:ℝ):ℂ) by push_cast; ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hqε)]
    dsimp only [q]
    linarith only [hε]
  have hLogs := (dyson_ascent_pair_half_height_geometry_of_gap x ht hv hv hMass hMass
    (a:=E) (b:=E) rfl rfl hP hN hT hInv hA hAP hX hE hE (q:=q) (r:=ε)
    hq.le hqε le_rfl (by rw [hCritical]; exact hwPhase) (by rw [hCritical]; exact hzPhase)
    (hHeight hq (hUpper _) hwPhase) (hHeight hε (hUpper _) hzPhase) hGap).2
  let L := 2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(q+ε)
  change |Real.log ‖w-z‖| ≤ L ∧ |Real.log ‖w-conj z‖| ≤ L at hLogs
  have hDefect := (C.own_core_reflected_log_defect_zero x ht hv hMass k hBand hP
    D.graph D.at_saddle D.phase S hS hZero hUpper hPhase hOwn hX hFar hRemote
    (-r/2) ⟨by linarith only [hr],by linarith only [hr]⟩).1
  have hStart : conj (C.leftArc.path (-T-1))=C.leftArc.path (-T-1) := by
    rw [C.left_start,Complex.conj_ofReal]
  rw [C.leftArc.reflectedPoleIntegral_eq_logs_of_defect_zero hStart hDefect,C.left_end]
  change ‖Complex.log (w-z)-Complex.log (w-conj z)‖ ≤ _
  have hNorm := norm_sub_le (Complex.log (w-z)) (Complex.log (w-conj z))
  have hLog1 := norm_complex_log_le_abs_real_log_norm_add_pi (w-z)
  have hLog2 := norm_complex_log_le_abs_real_log_norm_add_pi (w-conj z)
  have hBudget : 2*L+8 ≤ 4*(Real.log 768+7*Real.log P)+2*Real.log 2+2060 := by
    dsimp only [L]
    linarith only [hqε,hε1]
  linarith only [hNorm,hLog1,hLog2,hLogs.1,hLogs.2,Real.pi_lt_four,hBudget]

end
end AggarwalHuang
