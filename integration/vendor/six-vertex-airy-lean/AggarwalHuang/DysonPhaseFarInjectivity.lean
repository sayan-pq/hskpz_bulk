import AggarwalHuang.DysonPhaseLocalInverse
import AggarwalHuang.ComplexPositiveDerivativeCoLipschitz

/-!
# Injectivity of the actual phase far to the left and right

Outside the source and observation interval, every reciprocal has the
same sign in its real part. The real part of the phase derivative has
a fixed sign and magnitude at least the inverse time. Convexity then
gives quantitative injectivity throughout each upper half-plane sector.
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem inv_time_le_re_deriv_finiteDysonPhase_far_right {n : ℕ}
    (x : Fin n → ℝ) {t E R : ℝ} (ht : 0 < t) (hx : ∀ i,|x i| ≤ R) (hE : |E| ≤ R)
    {w : ℂ} (hw : 0 < w.im) (hFar : R+1 < w.re) :
    t⁻¹ ≤ (deriv (finiteDysonPhase t E x) w).re := by
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))
  rw [(hasDerivAt_finiteDysonPhase x ht E w hSlit).deriv,Complex.add_re,
    Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re]
  have hSum : 0 ≤ ∑ i : Fin n,Complex.reCLM ((w-(x i:ℂ))⁻¹) := by
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ ((w-(x i:ℂ))⁻¹).re
    rw [Complex.inv_re,Complex.sub_re,Complex.ofReal_re]
    exact div_nonneg (by linarith only [hFar,(abs_le.mp (hx i)).2]) (Complex.normSq_nonneg _)
  rw [←map_sum Complex.reCLM] at hSum
  change 0 ≤ (∑ i : Fin n,(w-(x i:ℂ))⁻¹).re at hSum
  have hLinear : t⁻¹ ≤ (w.re-E)/t := by
    rw [←one_div]
    exact div_le_div_of_nonneg_right (by linarith only [hFar,(abs_le.mp hE).2]) ht.le
  linarith only [hSum,hLinear]

theorem re_deriv_finiteDysonPhase_far_left_le_neg_inv_time {n : ℕ}
    (x : Fin n → ℝ) {t E R : ℝ} (ht : 0 < t) (hx : ∀ i,|x i| ≤ R) (hE : |E| ≤ R)
    {w : ℂ} (hw : 0 < w.im) (hFar : w.re < -R-1) :
    (deriv (finiteDysonPhase t E x) w).re ≤ -t⁻¹ := by
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))
  rw [(hasDerivAt_finiteDysonPhase x ht E w hSlit).deriv,Complex.add_re,
    Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re]
  have hSum : (∑ i : Fin n,Complex.reCLM ((w-(x i:ℂ))⁻¹)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    change ((w-(x i:ℂ))⁻¹).re ≤ 0
    rw [Complex.inv_re,Complex.sub_re,Complex.ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hFar,(abs_le.mp (hx i)).1]) (Complex.normSq_nonneg _)
  rw [←map_sum Complex.reCLM] at hSum
  change (∑ i : Fin n,(w-(x i:ℂ))⁻¹).re ≤ 0 at hSum
  have hLinear : (w.re-E)/t ≤ -t⁻¹ := by
    have h : (w.re-E)/t ≤ (-1:ℝ)/t :=
      div_le_div_of_nonneg_right (by linarith only [hFar,(abs_le.mp hE).1]) ht.le
    simpa only [neg_div,one_div] using h
  linarith only [hSum,hLinear]

theorem norm_sub_le_phase_sub_far_right {n : ℕ}
    (x : Fin n → ℝ) {t E R : ℝ} (ht : 0 < t) (hx : ∀ i,|x i| ≤ R) (hE : |E| ≤ R)
    {w z : ℂ} (hw : 0 < w.im ∧ R+1 < w.re) (hz : 0 < z.im ∧ R+1 < z.re) :
    t⁻¹*‖w-z‖ ≤ ‖finiteDysonPhase t E x w-finiteDysonPhase t E x z‖ := by
  let U := {q : ℂ | 0 < q.im ∧ R+1 < q.re}
  have hU : Convex ℝ U :=
    ((convex_Ioi (0:ℝ)).linear_preimage Complex.imCLM.toLinearMap).inter
      ((convex_Ioi (R+1)).linear_preimage Complex.reCLM.toLinearMap)
  have hDer : ∀ q ∈ U,HasDerivAt (finiteDysonPhase t E x) (deriv (finiteDysonPhase t E x) q) q := by
    intro q hq
    exact ((differentiableOn_finiteDysonPhase_upper x ht E).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hq.1)).hasDerivAt
  exact norm_sub_mul_le_of_re_derivative_ge hU hDer
    (fun q hq => inv_time_le_re_deriv_finiteDysonPhase_far_right x ht hx hE hq.1 hq.2) hz hw

theorem norm_sub_le_phase_sub_far_left {n : ℕ}
    (x : Fin n → ℝ) {t E R : ℝ} (ht : 0 < t) (hx : ∀ i,|x i| ≤ R) (hE : |E| ≤ R)
    {w z : ℂ} (hw : 0 < w.im ∧ w.re < -R-1) (hz : 0 < z.im ∧ z.re < -R-1) :
    t⁻¹*‖w-z‖ ≤ ‖finiteDysonPhase t E x w-finiteDysonPhase t E x z‖ := by
  let U := {q : ℂ | 0 < q.im ∧ q.re < -R-1}
  have hU : Convex ℝ U :=
    ((convex_Ioi (0:ℝ)).linear_preimage Complex.imCLM.toLinearMap).inter
      ((convex_Iio (-R-1)).linear_preimage Complex.reCLM.toLinearMap)
  have hDer : ∀ q ∈ U,HasDerivAt (fun w => -finiteDysonPhase t E x w)
      (-(deriv (finiteDysonPhase t E x) q)) q := by
    intro q hq
    exact (((differentiableOn_finiteDysonPhase_upper x ht E).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hq.1)).hasDerivAt).neg
  have hBound := norm_sub_mul_le_of_re_derivative_ge hU hDer
    (fun q hq => show t⁻¹ ≤ (-(deriv (finiteDysonPhase t E x) q)).re from by
      rw [Complex.neg_re]
      simpa only [neg_neg] using
        neg_le_neg (re_deriv_finiteDysonPhase_far_left_le_neg_inv_time x ht hx hE hq.1 hq.2)) hz hw
  simpa only [neg_sub_neg,norm_sub_rev] using hBound

theorem injectiveOn_finiteDysonPhase_far_right {n : ℕ}
    (x : Fin n → ℝ) {t E R : ℝ} (ht : 0 < t) (hx : ∀ i,|x i| ≤ R) (hE : |E| ≤ R) :
    InjOn (finiteDysonPhase t E x) {w : ℂ | 0 < w.im ∧ R+1 < w.re} := by
  intro w hw z hz hEq
  have h := norm_sub_le_phase_sub_far_right x ht hx hE hw hz
  rw [hEq,sub_self,norm_zero] at h
  have hNorm : ‖w-z‖=0 := by nlinarith only [h,norm_nonneg (w-z),inv_pos.mpr ht]
  exact sub_eq_zero.mp (norm_eq_zero.mp hNorm)

theorem injectiveOn_finiteDysonPhase_far_left {n : ℕ}
    (x : Fin n → ℝ) {t E R : ℝ} (ht : 0 < t) (hx : ∀ i,|x i| ≤ R) (hE : |E| ≤ R) :
    InjOn (finiteDysonPhase t E x) {w : ℂ | 0 < w.im ∧ w.re < -R-1} := by
  intro w hw z hz hEq
  have h := norm_sub_le_phase_sub_far_left x ht hx hE hw hz
  rw [hEq,sub_self,norm_zero] at h
  have hNorm : ‖w-z‖=0 := by nlinarith only [h,norm_nonneg (w-z),inv_pos.mpr ht]
  exact sub_eq_zero.mp (norm_eq_zero.mp hNorm)

end
end AggarwalHuang
