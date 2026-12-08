import AggarwalHuang.DysonGlobalSteepLogIntegral
import AggarwalHuang.DysonGlobalSteepEndpointIntegral

/-!
# Uniform weighted boundary slices in the finite contour formula
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 1200000

theorem dyson_exp_neg_mul_affine_le {C A r : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hr : 0 ≤ r) :
    Real.exp (-r)*(C+A*r) ≤ C+A := by
  have hExp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hR : r ≤ Real.exp r := by linarith only [Real.add_one_le_exp r]
  have hProduct := mul_le_mul_of_nonneg_right hR (Real.exp_nonneg (-r))
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hProduct
  have hFirst := mul_le_mul_of_nonneg_left hExp hC
  have hSecond := mul_le_mul_of_nonneg_left hProduct hA
  nlinarith only [hFirst,hSecond]

theorem dyson_global_steep_boundary_slice_integrals_le_affine {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) {r : ℝ} (hr : 0 ≤ r) :
    let s := stieltjesSpectralPoint u v
    let K (q : ℝ) := Real.exp (-q)*
      |Real.log ‖positiveCurveExtension W s q-positiveCurveExtension Z s r‖|
    let Kcross (q : ℝ) := Real.exp (-q)*
      |Real.log ‖positiveCurveExtension W s q-star (positiveCurveExtension Z s r)‖|
    Integrable K positiveExponentialMeasure ∧
      (∫ q,K q ∂positiveExponentialMeasure) ≤ Real.log 768+6*Real.log P+6*r+10 ∧
      Integrable Kcross positiveExponentialMeasure ∧
      (∫ q,Kcross q ∂positiveExponentialMeasure) ≤ Real.log 768+6*Real.log P+5*r+5 := by
  intro s K Kcross
  let M := Real.log 768+6*Real.log P
  have hM : 0 ≤ M := by
    have hConstant := Real.log_nonneg (by norm_num : (1:ℝ)≤768)
    have hLogP := Real.log_nonneg hP
    dsimp only [M]
    linarith only [hConstant,hLogP]
  have hBounds := dyson_global_steep_pair_log_bounds_of_commonCap x ht hv hMass k hHalf hA hX
    hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint
  have hEndpointBounds := dyson_global_steep_endpoint_log_bounds x ht hv hMass k hHalf hA hX
    hP hN hT hInvT hAP hE W hWUpper hWPhase hWEndpoint
  let L (q : ℝ) := |Real.log ‖positiveCurveExtension W s q-positiveCurveExtension Z s r‖|
  let Lcross (q : ℝ) := |Real.log ‖positiveCurveExtension W s q-star (positiveCurveExtension Z s r)‖|
  have hContinuous : ContinuousOn L (Ioi 0) := by
    apply (((continuousOn_positiveCurveExtension_Ioi W s).sub continuousOn_const).norm.log ?_).abs
    intro q hq
    change ‖positiveCurveExtension W s q-positiveCurveExtension Z s r‖ ≠ 0
    rw [positiveCurveExtension_of_pos W s hq]
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro hEq
    have hqPos : 0 < q := hq
    by_cases hrPos : 0 < r
    · rw [positiveCurveExtension_of_pos Z s hrPos] at hEq
      have h := (hWPhase ⟨q,hq⟩).symm.trans
        ((congrArg (finiteDysonPhase t (dysonGraphEdge t x u v) x) hEq).trans (hZPhase ⟨r,hrPos⟩))
      have hReal := congrArg Complex.re h
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hReal
      linarith only [hReal,hqPos,hrPos]
    · have hZero : r=0 := le_antisymm (le_of_not_gt hrPos) hr
      rw [hZero,positiveCurveExtension_zero] at hEq
      have h := hWPhase ⟨q,hq⟩
      rw [hEq] at h
      have hReal := congrArg Complex.re h
      simp only [Complex.sub_re,Complex.ofReal_re] at hReal
      linarith only [hReal,hqPos]
  have hContinuousCross : ContinuousOn Lcross (Ioi 0) := by
    apply (((continuousOn_positiveCurveExtension_Ioi W s).sub continuousOn_const).norm.log ?_).abs
    intro q hq
    change ‖positiveCurveExtension W s q-star (positiveCurveExtension Z s r)‖ ≠ 0
    rw [positiveCurveExtension_of_pos W s hq]
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro hEq
    have h := congrArg Complex.im hEq
    have hQ := hWUpper ⟨q,hq⟩
    by_cases hrPos : 0 < r
    · rw [positiveCurveExtension_of_pos Z s hrPos] at h
      rw [show (star (Z ⟨r,hrPos⟩)).im= -(Z ⟨r,hrPos⟩).im by simp] at h
      have hR := hZUpper ⟨r,hrPos⟩
      linarith only [h,hQ,hR]
    · have hZero : r=0 := le_antisymm (le_of_not_gt hrPos) hr
      rw [hZero,positiveCurveExtension_zero] at h
      rw [show (star s).im= -v by simp [s,stieltjesSpectralPoint_im]] at h
      linarith only [h,hQ,hv]
  have hBound (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) :
      L q ≤ (M+6*r)+6*q+2*q^(-(1/2:ℝ)) := by
    dsimp only [L]
    rw [positiveCurveExtension_of_pos W s hq]
    by_cases hrPos : 0 < r
    · rw [positiveCurveExtension_of_pos Z s hrPos]
      have hPair := (hBounds ⟨q,hq⟩ ⟨r,hrPos⟩).1
      have hLog := abs_log_add_le_half_inverse (show 0 < q from hq) hrPos
      dsimp only [M]
      nlinarith only [hPair,hLog]
    · have hZero : r=0 := le_antisymm (le_of_not_gt hrPos) hr
      rw [hZero,positiveCurveExtension_zero]
      have hPair := (hEndpointBounds ⟨q,hq⟩).1
      have hLog := abs_log_le_self_add_half_inverse (show 0 < q from hq)
      dsimp only [M]
      nlinarith only [hPair,hLog]
  have hBoundCross (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) : Lcross q ≤ (M+5*r)+5*q := by
    dsimp only [Lcross]
    rw [positiveCurveExtension_of_pos W s hq]
    by_cases hrPos : 0 < r
    · rw [positiveCurveExtension_of_pos Z s hrPos]
      have hPair := (hBounds ⟨q,hq⟩ ⟨r,hrPos⟩).2
      dsimp only [M]
      linarith only [hPair]
    · have hZero : r=0 := le_antisymm (le_of_not_gt hrPos) hr
      rw [hZero,positiveCurveExtension_zero]
      have hPair := (hEndpointBounds ⟨q,hq⟩).2
      dsimp only [M]
      linarith only [hPair]
  have hSameInt := integrable_exponentialLine_of_half_inverse_majorant
    (by positivity : 0 ≤ M+6*r) (by norm_num : (0:ℝ)≤6) (by norm_num : (0:ℝ)≤2)
    hContinuous (fun _ _ => abs_nonneg _) hBound
  have hSameBound := integral_exponentialLine_le_of_half_inverse_majorant
    (by positivity : 0 ≤ M+6*r) (by norm_num : (0:ℝ)≤6) (by norm_num : (0:ℝ)≤2)
    hContinuous (fun _ _ => abs_nonneg _) hBound
  have hCrossInt := integrable_exponentialLine_of_affine_majorant
    (by positivity : 0 ≤ M+5*r) (by norm_num : (0:ℝ)≤5)
    hContinuousCross (fun _ _ => abs_nonneg _) hBoundCross
  have hCrossBound := integral_exponentialLine_le_of_affine_majorant
    (by positivity : 0 ≤ M+5*r) (by norm_num : (0:ℝ)≤5)
    hContinuousCross (fun _ _ => abs_nonneg _) hBoundCross
  have hPi : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [Real.pi_lt_four]⟩
  refine ⟨hSameInt,?_,hCrossInt,?_⟩
  · change (∫ q,K q ∂positiveExponentialMeasure) ≤ M+6*r+10
    linarith only [hSameBound,hPi]
  · exact hCrossBound

theorem dyson_global_steep_boundary_slice_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) {r : ℝ} (hr : 0 ≤ r) :
    let s := stieltjesSpectralPoint u v
    let K (q : ℝ) := Real.exp (-q)*
      |Real.log ‖positiveCurveExtension W s q-positiveCurveExtension Z s r‖|
    let Kcross (q : ℝ) := Real.exp (-q)*
      |Real.log ‖positiveCurveExtension W s q-star (positiveCurveExtension Z s r)‖|
    Integrable K positiveExponentialMeasure ∧
      Real.exp (-r)*(∫ q,K q ∂positiveExponentialMeasure) ≤ Real.log 768+6*Real.log P+16 ∧
      Integrable Kcross positiveExponentialMeasure ∧
      Real.exp (-r)*(∫ q,Kcross q ∂positiveExponentialMeasure) ≤ Real.log 768+6*Real.log P+10 := by
  intro s K Kcross
  let M := Real.log 768+6*Real.log P
  have hM : 0 ≤ M := by
    have hConstant := Real.log_nonneg (by norm_num : (1:ℝ)≤768)
    have hLogP := Real.log_nonneg hP
    dsimp only [M]
    linarith only [hConstant,hLogP]
  obtain ⟨hSameInt,hSameBound,hCrossInt,hCrossBound⟩ :=
    dyson_global_steep_boundary_slice_integrals_le_affine x ht hv hMass k hHalf hA hX hP hN hT
      hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint hr
  have hSameWeighted := mul_le_mul_of_nonneg_left hSameBound (Real.exp_nonneg (-r))
  have hSameScalar := dyson_exp_neg_mul_affine_le (C := M+10) (A := 6)
    (by positivity) (by norm_num) hr
  have hCrossWeighted := mul_le_mul_of_nonneg_left hCrossBound (Real.exp_nonneg (-r))
  have hCrossScalar := dyson_exp_neg_mul_affine_le (C := M+5) (A := 5)
    (by positivity) (by norm_num) hr
  refine ⟨hSameInt,?_,hCrossInt,?_⟩
  · change Real.exp (-r)*(∫ q,K q ∂positiveExponentialMeasure) ≤ M+16
    nlinarith only [hSameWeighted,hSameScalar]
  · change Real.exp (-r)*(∫ q,Kcross q ∂positiveExponentialMeasure) ≤ M+10
    nlinarith only [hCrossWeighted,hCrossScalar]

end

end AggarwalHuang
