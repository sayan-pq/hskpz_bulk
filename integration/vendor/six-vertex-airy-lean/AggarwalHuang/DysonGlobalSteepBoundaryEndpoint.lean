import AggarwalHuang.DysonGlobalSteepBoundaryDecay
import AggarwalHuang.DysonMorseComplementCurveRegularity
import AggarwalHuang.ExponentialLogSliceEndpoint

/-!
# Convergence of contour log slices to their saddle boundary values
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 600000

theorem dyson_global_steep_boundary_slice_tendsto_saddle {m : ℕ}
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
      (𝓝 (stieltjesSpectralPoint u v))) :
    let s := stieltjesSpectralPoint u v
    Tendsto (fun r : ℝ => ∫ q,Real.exp (-q)*
      |Real.log ‖positiveCurveExtension W s q-positiveCurveExtension Z s r‖|
        ∂positiveExponentialMeasure) (𝓝[>] (0:ℝ))
      (𝓝 (∫ q,Real.exp (-q)*|Real.log ‖positiveCurveExtension W s q-s‖|
        ∂positiveExponentialMeasure)) ∧
    Tendsto (fun r : ℝ => ∫ q,Real.exp (-q)*
      |Real.log ‖positiveCurveExtension W s q-star (positiveCurveExtension Z s r)‖|
        ∂positiveExponentialMeasure) (𝓝[>] (0:ℝ))
      (𝓝 (∫ q,Real.exp (-q)*|Real.log ‖positiveCurveExtension W s q-star s‖|
        ∂positiveExponentialMeasure)) := by
  intro s
  let M := Real.log 768+6*Real.log P
  have hPair := dyson_global_steep_pair_log_bounds_of_commonCap x ht hv hMass k hHalf hA hX
    hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint
  have hIntegrals (r : ℝ) (hr : 0 < r) :=
    dyson_global_steep_boundary_slice_integrals_le_affine x ht hv hMass k hHalf hA hX hP hN hT
      hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint hr.le
  have hZLimit := tendsto_positiveCurveExtension_nhdsGT Z s hZEndpoint
  constructor
  · apply tendsto_exponential_log_slice_endpoint (C := M+6) (A := 6) (B := 2) hZLimit
    · intro q hq
      apply steep_positiveCurveExtension_ne_saddle x t (dysonGraphEdge t x u v) (-1)
        (by norm_num) s W _ hq
      intro q
      simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hWPhase q
    · intro r hr
      exact (hIntegrals r hr).1.aestronglyMeasurable
    · intro q r hq hr hrOne
      rw [positiveCurveExtension_of_pos W s hq,positiveCurveExtension_of_pos Z s hr]
      have h := (hPair ⟨q,hq⟩ ⟨r,hr⟩).1
      have hLog := abs_log_add_le_half_inverse hq hr
      dsimp only [M]
      linarith only [h,hLog,hrOne]
  · apply tendsto_exponential_log_slice_endpoint (C := M+6) (A := 6) (B := 2)
      ((continuous_star.tendsto s).comp hZLimit)
    · intro q hq hEq
      rw [positiveCurveExtension_of_pos W s hq] at hEq
      have h := congrArg Complex.im hEq
      rw [show (star s).im= -v by simp [s,stieltjesSpectralPoint_im]] at h
      have hPos := hWUpper ⟨q,hq⟩
      linarith only [h,hPos,hv]
    · intro r hr
      exact (hIntegrals r hr).2.2.1.aestronglyMeasurable
    · intro q r hq hr hrOne
      simp only [Function.comp_apply]
      rw [positiveCurveExtension_of_pos W s hq,positiveCurveExtension_of_pos Z s hr]
      have h := (hPair ⟨q,hq⟩ ⟨r,hr⟩).2
      have hPower := Real.rpow_nonneg hq.le (-(1/2:ℝ))
      dsimp only [M]
      linarith only [h,hrOne,hq,hPower]

end

end AggarwalHuang
