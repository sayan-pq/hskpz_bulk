import AggarwalHuang.DysonPhaseAscentHeight

/-! # A fixed-phase high curve is asymptotic to the observation's vertical line -/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

theorem abs_re_sub_observation_le_phase_budget_div_height {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E θ : ℝ) {w : ℂ}
    (hw : 0 < w.im) (hPhase : (finiteDysonPhase t E x w).im=θ) :
    |w.re-E| ≤ t*(|θ|+(n:ℝ)*Real.pi)/w.im := by
  let S := ∑ i,Complex.arg (w-(x i:ℂ))
  have hSNonneg : 0 ≤ S := Finset.sum_nonneg (fun i _ => Complex.arg_nonneg_iff.mpr
    (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.le))
  have hSUpper : S ≤ (n:ℝ)*Real.pi := by
    exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Complex.arg_le_pi (w-(x i:ℂ)))).trans_eq (by simp)
  have hSAbs : |S| ≤ (n:ℝ)*Real.pi := by rwa [abs_of_nonneg hSNonneg]
  have hLinear : (w.re-E)*w.im/t=θ-S := by
    have h := im_finiteDysonPhase_eq_linear_height_add_args x t E w
    rw [hPhase] at h
    change θ=(w.re-E)*w.im/t+S at h
    linarith only [h]
  have hBound : |(w.re-E)*w.im/t| ≤ |θ|+(n:ℝ)*Real.pi := by
    rw [hLinear]
    exact (abs_sub θ S).trans (add_le_add_right hSAbs _)
  rw [abs_div,abs_mul,abs_of_pos hw,abs_of_pos ht] at hBound
  have hMul := (div_le_iff₀ ht).mp hBound
  apply (le_div_iff₀ hw).mpr
  linarith only [hMul]

theorem tendsto_re_observation_of_fixed_phase_and_im_atTop
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E θ : ℝ)
    {A : Type*} {l : Filter A} (W : A → ℂ)
    (hHeight : Tendsto (fun q => (W q).im) l atTop)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).im=θ) :
    Tendsto (fun q => (W q).re) l (𝓝 E) := by
  have hBoundLimit : Tendsto (fun q => t*(|θ|+(n:ℝ)*Real.pi)/(W q).im) l (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hHeight).const_mul (t*(|θ|+(n:ℝ)*Real.pi))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hHeight.eventually_gt_atTop 0,hPhase,
    hBoundLimit.eventually (Iio_mem_nhds hε)] with q hq hP hSmall
  rw [Real.dist_eq]
  exact (abs_re_sub_observation_le_phase_budget_div_height x ht E θ hq hP).trans_lt hSmall

end AggarwalHuang
