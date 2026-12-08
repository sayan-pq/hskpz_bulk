import AggarwalHuang.DysonGlobalSteepBoundarySlice

/-!
# Vanishing of weighted contour boundary slices at infinity
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem tendsto_exp_neg_mul_affine_zero (C A : ℝ) :
    Tendsto (fun r : ℝ => Real.exp (-r)*(C+A*r)) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).add
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul A)
  simp only [pow_one,mul_zero,add_zero] at h
  convert h using 1
  funext r
  ring

theorem tendsto_exp_neg_mul_zero_of_affine_bound {F : ℝ → ℝ} {C A : ℝ}
    (hBound : ∀ r, 0 ≤ r → 0 ≤ F r ∧ F r ≤ C+A*r) :
    Tendsto (fun r : ℝ => Real.exp (-r)*F r) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (tendsto_exp_neg_mul_affine_zero C A)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact mul_nonneg (Real.exp_nonneg _) (hBound r hr).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact mul_le_mul_of_nonneg_left (hBound r hr).2 (Real.exp_nonneg _)

theorem dyson_global_steep_boundary_slice_tendsto_zero {m : ℕ}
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
    Tendsto (fun r : ℝ => Real.exp (-r)*
      ∫ q,Real.exp (-q)*|Real.log ‖positiveCurveExtension W s q-positiveCurveExtension Z s r‖|
        ∂positiveExponentialMeasure) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ => Real.exp (-r)*
      ∫ q,Real.exp (-q)*|Real.log ‖positiveCurveExtension W s q-star (positiveCurveExtension Z s r)‖|
        ∂positiveExponentialMeasure) atTop (𝓝 0) := by
  intro s
  have hBounds (r : ℝ) (hr : 0 ≤ r) :=
    dyson_global_steep_boundary_slice_integrals_le_affine x ht hv hMass k hHalf hA hX hP hN hT
      hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint hr
  constructor
  · apply tendsto_exp_neg_mul_zero_of_affine_bound
      (C := Real.log 768+6*Real.log P+10) (A := 6)
    intro r hr
    constructor
    · exact integral_nonneg (fun q => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
    · have h := (hBounds r hr).2.1
      linarith only [h]
  · apply tendsto_exp_neg_mul_zero_of_affine_bound
      (C := Real.log 768+6*Real.log P+5) (A := 5)
    intro r hr
    constructor
    · exact integral_nonneg (fun q => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
    · have h := (hBounds r hr).2.2.2
      linarith only [h]

end

end AggarwalHuang
