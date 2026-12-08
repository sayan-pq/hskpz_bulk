import AggarwalHuang.DysonInversePhaseCrossPair
import AggarwalHuang.DysonMixedSteepSourceRadius
import AggarwalHuang.DysonSteepPhaseCycle
import AggarwalHuang.HalfExponentialQuarticPoleMoment

/-! # An explicit polynomial-log Gaussian moment of the actual inverse phase gradient -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_steep_inverse_gradient_norm_le_radius_weight {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v q σ B : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hq : 0 < q) (hσ : |σ|=1) (hB : 1 ≤ B) {w : ℂ} (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((σ*q:ℝ):ℂ))
    (hNorm : ‖w‖ ≤ B+q) :
    ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖ ≤
      8*B*(1+q⁻¹)*(1+q)^4 := by
  let R := q/(4*(1+q))
  let L := ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖
  have hR : 0 < R := by dsimp only [R];positivity
  have hRQuarter : R ≤ 1/4 := by
    dsimp only [R]
    apply (div_le_iff₀ (by positivity : 0 < 4*(1+q))).mpr
    linarith only [hq]
  have hRQ : R ≤ q := by
    dsimp only [R]
    apply (div_le_iff₀ (by positivity : 0 < 4*(1+q))).mpr
    nlinarith only [hq,sq_nonneg q]
  have hMargin : R+|(finiteDysonPhase t (dysonGraphEdge t x u v) x w).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := by
    rw [hPhase]
    simp only [Complex.add_im,Complex.ofReal_im,add_zero]
    linarith only [hRQuarter,hBand]
  have hCritical : R ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖ := by
    rw [hPhase,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_mul,hσ,one_mul,abs_of_pos hq]
    exact hRQ
  have hG := dyson_inverse_phase_gradient_height_bound x ht hv hMass k hw hR hMargin hCritical
  have hHeight : w.im ≤ B*(1+q) := by
    have h := (Complex.im_le_norm w).trans hNorm
    have hProd := mul_nonneg (sub_nonneg.mpr hB) hq.le
    nlinarith only [h,hProd]
  have hMain : L ≤ 8*B*(1+q)^2/q := by
    have hG' : (q*L)/(4*(1+q)) ≤ 2*(B*(1+q)) := by
      have h := hG.trans (mul_le_mul_of_nonneg_left hHeight (by norm_num : (0:ℝ) ≤ 2))
      convert h using 1
      dsimp only [R,L]
      ring
    have h := (div_le_iff₀ (by positivity : 0 < 4*(1+q))).mp hG'
    apply (le_div_iff₀ hq).mpr
    nlinarith only [h]
  have hInv : q⁻¹ ≤ 1+q⁻¹ := by linarith only []
  have hPower : (1+q)^2 ≤ (1+q)^4 := pow_le_pow_right₀ (by linarith only [hq]) (by norm_num)
  have hWeight := mul_le_mul hInv hPower (by positivity : 0 ≤ (1+q)^2) (by positivity : 0 ≤ 1+q⁻¹)
  have hScale := mul_le_mul_of_nonneg_left hWeight (by positivity : 0 ≤ 8*B)
  exact hMain.trans (by convert hScale using 1 <;> ring)

theorem dyson_steep_inverse_gradient_halfGaussian_cutoff_moment_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P) (hσ : |σ|=1)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((σ*q.val:ℝ):ℂ)) :
    let s := stieltjesSpectralPoint u v
    let K := fun q : ℝ => Real.exp (-q/2)*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (positiveCurveExtension W s q))⁻¹‖
    IntegrableOn K (Ioi ((P^2)⁻¹)) volume ∧
      (∫ q in Ioi ((P^2)⁻¹),K q) ≤ 20000000*P^3*Real.log P := by
  intro s K
  let E := dysonGraphEdge t x u v
  let B := dysonPhasePairRadiusBase (m+1) t E A (finiteDysonPhase t E x s)
  let μ := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    nlinarith only [hP,sq_nonneg (P-2)]
  have hB : 1 ≤ B := (dysonPhasePairRadiusBase_bounds (n:=m+1) (E:=E) ht.le hA
    (finiteDysonPhase t E x s)).1
  have hN' : ((m+1:ℕ):ℝ) ≤ P := by simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN
  have hCap := norm_dysonSaddlePhase_le_commonCap x ht hv hMass hP1 hN hT hInv hA hAP hX hE
  have hBCap : B ≤ 256*P^3 := dysonPhasePairRadiusBase_le_commonCap_cube hP1 hN' hT hA hAP hE hCap
  have hKM : Measurable K := (by fun_prop : Measurable (fun q : ℝ => Real.exp (-q/2))).mul
    (((measurable_deriv (finiteDysonPhase t E x)).comp (measurable_positiveComplexCurveExtension W s)).inv.norm)
  have hDom (q : ℝ) (hq : q ∈ Ioi ((P^2)⁻¹)) : K q ≤ 8*B*halfExponentialQuarticPoleWeight q := by
    have hq0 : 0 < q := hε.trans hq
    have hWN := norm_steep_point_le_source_radius x ht hA hX hq0.le hσ (hPhase ⟨q,hq0⟩)
    have hPoint := dyson_steep_inverse_gradient_norm_le_radius_weight x ht hv hMass k hBand
      hq0 hσ hB (hUpper ⟨q,hq0⟩) (hPhase ⟨q,hq0⟩) hWN
    have h := mul_le_mul_of_nonneg_left hPoint (Real.exp_nonneg (-q/2))
    simpa only [K,positiveCurveExtension_of_pos W s hq0,halfExponentialQuarticPoleWeight,mul_assoc,mul_left_comm,mul_comm] using h
  have hWeight := halfExponentialQuarticPoleWeight_integrable_integral_le hε hε1
  have hM := hWeight.1.const_mul (8*B)
  have hI : Integrable K μ := hM.mono' hKM.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono (fun q hq => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [K];positivity)]
      exact hDom q hq))
  have hCompare := integral_mono_ae hI hM ((ae_restrict_mem measurableSet_Ioi).mono hDom)
  rw [integral_const_mul] at hCompare
  have hBound := (halfExponentialQuarticPoleWeight_integral_le_log hP)
  have hLog : 0 ≤ Real.log P := Real.log_nonneg hP1
  refine ⟨hI,?_⟩
  calc
    _ ≤ (8*B)*(6000*Real.log P) := hCompare.trans (mul_le_mul_of_nonneg_left hBound (by positivity))
    _ ≤ (8*(256*P^3))*(6000*Real.log P) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBCap (by norm_num)) (mul_nonneg (by norm_num) hLog)
    _ ≤ 20000000*P^3*Real.log P := by nlinarith only [mul_nonneg (pow_nonneg hP0.le 3) hLog]

end
end AggarwalHuang
