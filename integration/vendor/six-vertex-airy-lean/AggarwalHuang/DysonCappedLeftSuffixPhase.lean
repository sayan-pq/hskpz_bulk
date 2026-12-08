import AggarwalHuang.DysonCappedFarRealPhase
import AggarwalHuang.DysonContourSubarcs

/-! # Real phase on a truncated incoming cap and radial arm -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem DysonRealCappedFarArcPair.left_suffix_real_phase
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v A r T p : ℝ}
    (ht : 0 < t) (hSource : ∀ i, |x i| ≤ A)
    (S : ℝ → ℂ) (hUpper : ∀ q, 0 < (S q).im)
    (hPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (S q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * q^2 / 2 : ℝ) : ℂ))
    {GA GB : VerticalGraph} (C : DysonRealCappedFarArcPair S GA GB r T)
    (hp : 0 ≤ p) (hrp : r ≤ p) (hpT : p ≤ T)
    (hFar : A + Real.sqrt (((m+1 : ℕ) : ℝ) * t) + 1 ≤ |(S (-T)).re|) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    ∀ q ∈ Icc (-T-1) (-p), (Φ (S (-p))).re ≤ (Φ (C.leftArc.path q)).re := by
  intro Φ q hq
  have hRad (z : ℝ) (hz : z ≤ -p) : (Φ (S (-p))).re ≤ (Φ (S z)).re := by
    change (finiteDysonPhase t (dysonGraphEdge t x u v) x (S (-p))).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (S z)).re
    rw [hPhase,hPhase]
    simp only [Complex.add_re,Complex.ofReal_re]
    have hpz : p ≤ -z := by linarith only [hz]
    have hsq : (-p)^2 ≤ z^2 := by
      simpa only [neg_sq] using (sq_le_sq₀ hp (hp.trans hpz)).2 hpz
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)) (by norm_num)) _
  by_cases hqT : q ≤ -T
  · rw [C.left_cap q ⟨hq.1,hqT⟩]
    have hRange := affineIntervalParameter_mapsTo (hUpper (-T)).le
      (show -T-1 < -T by linarith) ⟨hq.1,hqT⟩
    have hCap := re_finiteDysonPhase_vertical_cap_far_ge x ht (dysonGraphEdge t x u v)
      (S (-T)).re A hSource hFar hRange.1 hRange.2 (hUpper (-T))
    rw [show verticalLinePoint (S (-T)).re (S (-T)).im = S (-T) from Complex.re_add_im _] at hCap
    exact (hRad (-T) (neg_le_neg hpT)).trans hCap
  · rw [C.left_radial q ⟨le_of_not_ge hqT,hq.2.trans (neg_le_neg hrp)⟩]
    exact hRad q hq.2

end
end AggarwalHuang
