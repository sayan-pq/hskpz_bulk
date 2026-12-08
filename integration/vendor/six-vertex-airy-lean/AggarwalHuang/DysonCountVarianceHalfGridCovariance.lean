import AggarwalHuang.DysonCountVarianceHalfGrid
import AggarwalHuang.DysonSeparatedVarianceNarrowWindow

/-!
# Uniform actual variance from narrow half-quantile covariances

The genuine Gaussian Wegner estimate removes the physical threshold
window. The proved count-mean bound and plateau-safe half-grid
interpolation then cover every threshold. Only the displayed actual
half-quantile covariance estimate remains as an analytic input.
-/
namespace AggarwalHuang
open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
noncomputable section

theorem closedDysonCountVariance_le_of_narrow_midquantile_covariances_commonCap {m : ℕ}
    {t A P C : ℝ} (ht : 0 < t) (x : closedChamber (m+1))
    (hA : 0 ≤ A) (hX : ∀ i, |x.val i| ≤ A) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P)
    (hC : 0 ≤ C) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let η := (20000*P^10)⁻¹
    (∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      |covariance (fun y => (gueCountAbove (q+η) y:ℝ))
        (fun y => (gueCountAbove (q-η) y:ℝ)) (dysonMotionMeasure t x)| ≤ C) →
    ∀ s : ℝ, closedDysonCountVariance t x s ≤
      12*C+6*(24*(Real.log 768+6*Real.log (10*P))+313)^2+9 := by
  intro μ hμ hτ ν η hCov s
  have hVar := closedDysonCountVariance_le_of_midquantile_variance_commonCap
    ht x hA hX hP hN hT hInvT hAP (V := 2*C+1) (by positivity)
  have hHalf : ∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      closedDysonCountVariance t x q ≤ 2*C+1 := by
    intro i
    have h := dysonCountVariance_le_narrow_polynomial_separated_covariance
      (by omega : 0 < m+1) ht hP (by simpa [criticalCount] using hN) hInvT x
      (upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m))
    exact h.trans (by gcongr; exact hCov i)
  have h := hVar hHalf s
  nlinarith only [h]

theorem closedDysonCountVariance_le_of_narrow_midquantile_covariances_polynomial_sources {m : ℕ}
    {t D C : ℝ} (ht : 0 < t) (x : closedChamber (m+1))
    (hN : 2 ≤ criticalCount m) (hD : 1 ≤ D)
    (hX : ∀ i, |x.val i| ≤ (criticalCount m)^D)
    (hT : t ≤ (criticalCount m)^D) (hInvT : t⁻¹ ≤ (criticalCount m)^D)
    (hC : 0 ≤ C) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let η := (20000*((criticalCount m)^D)^10)⁻¹
    (∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      |covariance (fun y => (gueCountAbove (q+η) y:ℝ))
        (fun y => (gueCountAbove (q-η) y:ℝ)) (dysonMotionMeasure t x)| ≤ C) →
    ∀ s : ℝ, closedDysonCountVariance t x s ≤
      12*C+6*(4096*D*Real.log (criticalCount m))^2+9 := by
  intro μ hμ hτ ν η hCov s
  have hOne : 1 ≤ criticalCount m := by linarith only [hN]
  have hPower : criticalCount m ≤ (criticalCount m)^D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hOne hD
  have hVar := closedDysonCountVariance_le_of_midquantile_variance_polynomial_sources
    ht x hN hD hX hT hInvT (V := 2*C+1) (by positivity)
  have hHalf : ∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      closedDysonCountVariance t x q ≤ 2*C+1 := by
    intro i
    have h := dysonCountVariance_le_narrow_polynomial_separated_covariance
      (by omega : 0 < m+1) ht (hOne.trans hPower)
      (by simpa [criticalCount] using hPower) hInvT x
      (upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m))
    exact h.trans (by gcongr; exact hCov i)
  have h := hVar hHalf s
  nlinarith only [h]

/-- The proved mean error does not increase a logarithm-to-the-eighth
variance rate. Constants are deliberately coarse and explicit. -/
theorem dyson_halfGrid_variance_logEight_budget {N D C : ℝ}
    (hN : 2 ≤ N) (hD : 1 ≤ D) :
    12*C*(D^8*(Real.log N)^8)+6*(4096*D*Real.log N)^2+9 ≤
      (12*C+10000000000)*D^8*(Real.log N)^8 := by
  let l := Real.log N
  have hTwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hMono := Real.log_le_log (by norm_num : (0:ℝ) < 2) hN
  have hL : (1/2:ℝ) ≤ l := by dsimp only [l]; norm_num at hTwo; linarith only [hTwo,hMono]
  have hL6 : (1/64:ℝ) ≤ l^6 := by
    have h : (1/2:ℝ)^6 ≤ l^6 := by gcongr
    norm_num at h
    exact h
  have hL8 : (1/256:ℝ) ≤ l^8 := by
    have h : (1/2:ℝ)^8 ≤ l^8 := by gcongr
    norm_num at h
    exact h
  have hL2 : l^2 ≤ 64*l^8 := by
    have h := mul_le_mul_of_nonneg_left hL6 (sq_nonneg l)
    nlinarith only [h,show l^2*l^6=l^8 by ring]
  have hD8 : 1 ≤ D^8 := one_le_pow₀ hD
  have hD28 : D^2 ≤ D^8 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hD : 1 ≤ D^6) (sq_nonneg D)
    nlinarith only [h,show D^2*D^6=D^8 by ring]
  have hMain := mul_le_mul hD28 hL2 (sq_nonneg l) (pow_nonneg (by linarith only [hD] : 0 ≤ D) 8)
  have hConst : (1/256:ℝ) ≤ D^8*l^8 :=
    hL8.trans (le_mul_of_one_le_left (pow_nonneg (by linarith only [hL] : 0 ≤ l) 8) hD8)
  change 12*C*(D^8*l^8)+6*(4096*D*l)^2+9 ≤ (12*C+10000000000)*D^8*l^8
  nlinarith only [hMain,hConst]

theorem closedDysonCountVariance_logEight_le_of_narrow_midquantile_covariances {m : ℕ}
    {t D C : ℝ} (ht : 0 < t) (x : closedChamber (m+1))
    (hN : 2 ≤ criticalCount m) (hD : 1 ≤ D)
    (hX : ∀ i, |x.val i| ≤ (criticalCount m)^D)
    (hT : t ≤ (criticalCount m)^D) (hInvT : t⁻¹ ≤ (criticalCount m)^D)
    (hC : 0 ≤ C) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let η := (20000*((criticalCount m)^D)^10)⁻¹
    (∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      |covariance (fun y => (gueCountAbove (q+η) y:ℝ))
        (fun y => (gueCountAbove (q-η) y:ℝ)) (dysonMotionMeasure t x)| ≤
          C*(D^8*(Real.log (criticalCount m))^8)) →
    ∀ s : ℝ, closedDysonCountVariance t x s ≤
      (12*C+10000000000)*D^8*(Real.log (criticalCount m))^8 := by
  intro μ hμ hτ ν η hCov s
  have hC' : 0 ≤ C*(D^8*(Real.log (criticalCount m))^8) := by positivity
  exact (closedDysonCountVariance_le_of_narrow_midquantile_covariances_polynomial_sources
    ht x hN hD hX hT hInvT hC' hCov s).trans
      (by simpa only [mul_assoc] using dyson_halfGrid_variance_logEight_budget (C := C) hN hD)

end
end AggarwalHuang
