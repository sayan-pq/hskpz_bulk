import AggarwalHuang.DysonDescentObservationDifferenceTransfer
import AggarwalHuang.DysonObservationShiftSourceEnvelope
import AggarwalHuang.DysonMorseLeftTubeSinglePoleBound
import AggarwalHuang.DysonWholeInverseGradientMoment

/-! # A quantitative observation change on every actual descent sheet -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dysonMorse_tube_observation_difference_phase_point {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P r a q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹)
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹)
    (hSmall : 8*r ≤ v/400) {c z : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ p,0 < (W p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (W p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(p.val:ℂ))
    (hq : 0 < q) (f : Bool) :
    let s := stieltjesSpectralPoint u v
    let ζ := dysonConjugateIf f z
    r*‖dysonDescentObservationDifferencePhaseIntegrand x t (dysonGraphEdge t x u v) a W s ζ q‖ ≤
      144*|(a-dysonGraphEdge t x u v)/t| *
        (Real.exp (-q/2)*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
          (positiveCurveExtension W s q))⁻¹‖) := by
  intro s ζ
  let b := dysonGraphEdge t x u v
  let w := positiveCurveExtension W s q
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let d := |(a-b)/t|
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hw : 0 < w.im := by simpa only [w,positiveCurveExtension_of_pos W s hq] using hUpper ⟨q,hq⟩
  have hWP : finiteDysonPhase t b x w=finiteDysonPhase t b x s-(q:ℂ) := by
    simpa only [b,w,s,positiveCurveExtension_of_pos W s hq] using hPhase ⟨q,hq⟩
  have hs : ‖s‖ ≤ 2*P := norm_dysonSaddle_le_two_commonCap x ht hv hMass hX hP0 hN hT hAP
  have hvP : v ≤ 2*P := by
    have h := (Complex.im_le_norm s).trans hs
    simpa only [s,stieltjesSpectralPoint_im] using h
  have hzNorm : ‖z‖ ≤ 4*P := by
    have h := norm_add_le (z-s) s
    rw [sub_add_cancel] at h
    have hNear : ‖z-s‖ < v/400 := by simpa only [s,dist_eq_norm] using Metric.mem_ball.mp hz
    linarith only [h,hNear,hs,hvP,hP0]
  have hζNorm : ‖ζ‖ ≤ 4*P := by cases f <;> simpa [ζ,dysonConjugateIf] using hzNorm
  have hNodes : ∀ i,ζ ≠ (x i:ℂ) := by
    have hzUpper : 0 < z.im := by
      have h := (Complex.abs_im_le_norm (z-s)).trans_lt
        (by simpa only [s,dist_eq_norm] using Metric.mem_ball.mp hz)
      simp only [Complex.sub_im,s,stieltjesSpectralPoint_im] at h
      linarith only [(abs_lt.mp h).1,hv]
    intro i he
    cases f
    · have h := congrArg Complex.im he
      simp [ζ,dysonConjugateIf] at h
      linarith only [h,hzUpper]
    · have h := congrArg Complex.im he
      simp [ζ,dysonConjugateIf] at h
      linarith only [h,hzUpper]
  have hExp := exp_observation_shift_norm_le_halfGaussian_envelope x ht hv hMass hP1 hN hT hInv
    hA hAP hX hE hShift hq.le hζNorm hWP
  have hPole := dysonMorse_left_tube_descent_singlePole_bound x ht hv hMass hP hr hScale hSmall
    hc hDirection hz hLeft hNorm hw hq.le hWP
  have hPoleF : r*‖F w/(F ζ*(w-ζ))‖ ≤ 48*Real.exp (-q) := by
    cases f
    · exact hPole.1
    · exact hPole.2
  rw [dysonDescentObservationDifferencePhaseIntegrand_eq_shift x ht b a W s ζ q hNodes]
  have hPoint := norm_observation_difference_double_pole_le_single_pole
    (((a-b)/t:ℝ):ℂ) (w-ζ) (-(deriv (finiteDysonPhase t b x) w)⁻¹) (F w/F ζ)
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_neg] at hPoint
  rw [show -((((a-b)/t:ℝ):ℂ)*(w-ζ)) = -(((a-b)/t:ℝ):ℂ)*(w-ζ) by ring] at hPoint
  have hExpProduct : Real.exp (-q)*Real.exp (q/2)=Real.exp (-q/2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ r*(d*‖(deriv (finiteDysonPhase t b x) w)⁻¹‖*‖F w/F ζ‖*
        Real.exp (d*‖w-ζ‖)/‖w-ζ‖) := mul_le_mul_of_nonneg_left hPoint hr.le
    _ = d*‖(deriv (finiteDysonPhase t b x) w)⁻¹‖ *
        (r*‖F w/(F ζ*(w-ζ))‖)*Real.exp (d*‖w-ζ‖) := by
      simp only [norm_div,norm_mul]
      ring
    _ ≤ d*‖(deriv (finiteDysonPhase t b x) w)⁻¹‖ *
        (48*Real.exp (-q))*(3*Real.exp (q/2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPoleF (by dsimp only [d];positivity)) hExp
        (Real.exp_nonneg _) (by dsimp only [d];positivity)
    _ = 144*d*((Real.exp (-q)*Real.exp (q/2))*‖(deriv (finiteDysonPhase t b x) w)⁻¹‖) := by ring
    _ = _ := by rw [hExpProduct]

theorem dysonMorse_tube_observation_difference_phase_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P r a : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹)
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹)
    (hSmall : 8*r ≤ v/400) {c z : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ p,0 < (W p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (W p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(p.val:ℂ))
    (f : Bool) :
    let s := stieltjesSpectralPoint u v
    let J := dysonDescentObservationDifferencePhaseIntegrand x t (dysonGraphEdge t x u v) a W s (dysonConjugateIf f z)
    IntegrableOn J (Ioi (0:ℝ)) ∧
      (∫ q in Ioi (0:ℝ),‖J q‖) ≤ 4320000000*|(a-dysonGraphEdge t x u v)/t| *P^3*Real.log P/r ∧
      ‖∫ q in Ioi (0:ℝ),J q‖ ≤ 4320000000*|(a-dysonGraphEdge t x u v)/t| *P^3*Real.log P/r := by
  intro s J
  let K := fun q : ℝ => Real.exp (-q/2)*
    ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (positiveCurveExtension W s q))⁻¹‖
  let C := 144*|(a-dysonGraphEdge t x u v)/t|/r
  have hRoot := dyson_steep_inverse_gradient_halfGaussian_whole_moment_le_commonCap x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX hE (σ:= -1) (by norm_num) W hUpper
    (by intro p;simpa only [neg_mul,one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hPhase p)
  dsimp only at hRoot
  have hKI : IntegrableOn K (Ioi (0:ℝ)) := by simpa only [K,s] using hRoot.1
  have hKB : (∫ q in Ioi (0:ℝ),K q) ≤ 30000000*P^3*Real.log P := by simpa only [K,s] using hRoot.2
  have hDom (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) : ‖J q‖ ≤ C*K q := by
    have h := dysonMorse_tube_observation_difference_phase_point x ht hv hMass hP hN hT hInv
      hA hAP hX hE hShift hr hScale hSmall hc hDirection hz hLeft hNorm W hUpper hPhase hq f
    change r*‖J q‖ ≤ 144*|(a-dysonGraphEdge t x u v)/t| *K q at h
    have hDiv : ‖J q‖ ≤ (144*|(a-dysonGraphEdge t x u v)/t| *K q)/r :=
      (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using h)
    exact hDiv.trans_eq (by dsimp only [C];ring)
  have hJM : Measurable J := by
    unfold J dysonDescentObservationDifferencePhaseIntegrand
    have hW := measurable_positiveComplexCurveExtension W s
    have hD := (measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)).comp hW
    have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable.comp hW
    have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)).continuous.measurable.comp hW
    exact ((hD.inv.neg.mul ((hFa.div_const _).sub (hFb.div_const _))).div ((hW.sub_const _).pow_const 2))
  have hCI : IntegrableOn (fun q => C*K q) (Ioi (0:ℝ)) := hKI.const_mul C
  have hJI : IntegrableOn J (Ioi (0:ℝ)) := hCI.mono' hJM.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono hDom)
  have hBound := integral_mono_ae hJI.norm hCI ((ae_restrict_mem measurableSet_Ioi).mono hDom)
  rw [integral_const_mul] at hBound
  have hFinal : (∫ q in Ioi (0:ℝ),‖J q‖) ≤ 4320000000*|(a-dysonGraphEdge t x u v)/t| *P^3*Real.log P/r :=
    hBound.trans ((mul_le_mul_of_nonneg_left hKB (by dsimp only [C];positivity)).trans_eq (by dsimp only [C];ring))
  exact ⟨hJI,hFinal,(norm_integral_le_integral_norm J).trans hFinal⟩

end
end AggarwalHuang
