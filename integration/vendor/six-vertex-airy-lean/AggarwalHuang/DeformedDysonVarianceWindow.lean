import AggarwalHuang.DeformedDysonVarianceIntegral

/-!
# A logarithmic variance window for the actual deformed kernel
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson
open scoped Interval

noncomputable section

theorem continuous_dysonDeformedKernel_pair {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    Continuous (fun p : ℝ×ℝ => dysonDeformedKernel t x p.1 p.2) := by
  unfold dysonDeformedKernel heatDensity
  fun_prop

theorem integral_crossThreshold_rectangle_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ×ℝ → E)
    {s D : ℝ} (hD : 0≤D)
    (hA : IntegrableOn f (Ioc s (s+D) ×ˢ Ioc (s-D) s) ((volume : Measure ℝ).prod volume))
    (hQ : IntegrableOn (fun p : ℝ×ℝ => f (s+p.1,s-p.2))
      (Ioc 0 D ×ˢ Ioc 0 D) ((volume : Measure ℝ).prod volume)) :
    (∫ p in Ioc s (s+D) ×ˢ Ioc (s-D) s, f p ∂((volume : Measure ℝ).prod volume)) =
      ∫ p in Ioc 0 D ×ˢ Ioc 0 D, f (s+p.1,s-p.2) ∂((volume : Measure ℝ).prod volume) := by
  rw [setIntegral_prod _ hA,setIntegral_prod _ hQ]
  have hsD : s≤s+D := by linarith only [hD]
  have hDs : s-D≤s := by linarith only [hD]
  simp_rw [← intervalIntegral.integral_of_le hsD,← intervalIntegral.integral_of_le hDs,
    ← intervalIntegral.integral_of_le hD]
  have hOuter := intervalIntegral.integral_comp_add_left
    (fun y => ∫ z in (s-D)..s, f (y,z)) s (a:=0) (b:=D)
  simp only [add_zero] at hOuter
  rw [← hOuter]
  apply intervalIntegral.integral_congr
  intro a _
  have hInner := intervalIntegral.integral_comp_sub_left (fun z => f (s+a,z)) s (a:=0) (b:=D)
  simpa only [sub_zero] using hInner.symm

set_option maxHeartbeats 800000 in
/-- A uniform inverse-square product bound within a finite window gives
its logarithmic contribution to the actual deformed Dyson variance. -/
theorem norm_integral_dysonDeformedKernel_crossWindow_le {n : ℕ}
    (t : ℝ) (x : Fin n → ℝ) (s : ℝ) {ε D C : ℝ}
    (hε : 0<ε) (hD : 0≤D) (hC : 0≤C)
    (hBound : ∀ a∈Ioc 0 D, ∀ b∈Ioc 0 D,
      |dysonDeformedKernel t x (s+a) (s-b) * dysonDeformedKernel t x (s-b) (s+a)|≤
        C*((ε+a+b)⁻¹^2)) :
    |∫ p in Ioc s (s+D) ×ˢ Ioc (s-D) s,
      dysonDeformedKernel t x p.1 p.2 * dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume)|≤C*Real.log (1+D/ε) := by
  let K (p : ℝ×ℝ) := dysonDeformedKernel t x p.1 p.2 * dysonDeformedKernel t x p.2 p.1
  let f (p : ℝ×ℝ) := K (s+p.1,s-p.2)
  let Q : Set (ℝ×ℝ) := Ioc 0 D ×ˢ Ioc 0 D
  have hK : Continuous K := by
    have h := continuous_dysonDeformedKernel_pair t x
    have hSwap := h.comp (continuous_swap : Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ))
    exact h.mul hSwap
  have hTranslate : Continuous (fun p : ℝ × ℝ => (s+p.1,s-p.2)) := by fun_prop
  have hf : Continuous f := hK.comp hTranslate
  have hKI : IntegrableOn K (Ioc s (s+D) ×ˢ Ioc (s-D) s) ((volume : Measure ℝ).prod volume) :=
    (hK.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hfI : IntegrableOn f Q ((volume : Measure ℝ).prod volume) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hEq := integral_crossThreshold_rectangle_eq K hD hKI hfI
  change (∫ p in _, K p ∂_)=(∫ p in Q, f p ∂_) at hEq
  rw [hEq]
  obtain ⟨hBI,hB⟩ := integrable_regularized_crossThresholdKernel_and_integral_le hε hD
  dsimp only at hBI hB
  have hAE : ∀ᵐ p ∂(((volume : Measure ℝ).prod volume).restrict Q),
      ‖f p‖≤C*((ε+p.1+p.2)⁻¹^2) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact hBound p.1 hp.1 p.2 hp.2
  have h : ‖∫ p in Q, f p ∂((volume : Measure ℝ).prod volume)‖≤C*Real.log (1+D/ε) := by
    refine (norm_integral_le_of_norm_le (hBI.const_mul C) hAE).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hB hC
  simpa only [Real.norm_eq_abs] using h

/-- The remaining quantitative task is a kernel-product estimate in the
window and an integrable bound on its complement. -/
theorem deformedDysonCountVariance_le_log_of_kernel_bounds {n : ℕ} {t : ℝ}
    (ht : 0<t) {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ) {ε D C T : ℝ}
    (hε : 0<ε) (hD : 0≤D) (hC : 0≤C)
    (hBound : ∀ a∈Ioc 0 D, ∀ b∈Ioc 0 D,
      |dysonDeformedKernel t x (s+a) (s-b) * dysonDeformedKernel t x (s-b) (s+a)|≤
        C*((ε+a+b)⁻¹^2))
    (hTail : (∫ p in (Ioi s ×ˢ Iic s)\(Ioc s (s+D) ×ˢ Ioc (s-D) s),
      dysonDeformedKernel t x p.1 p.2 * dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume))≤T) :
    deformedDysonCountVariance t x s≤C*Real.log (1+D/ε)+T := by
  apply deformedDysonCountVariance_le_of_crossProduct_bounds ht hx s
    (Ioc s (s+D) ×ˢ Ioc (s-D) s) (measurableSet_Ioc.prod measurableSet_Ioc)
    (prod_mono Ioc_subset_Ioi_self Ioc_subset_Iic_self) _ hTail
  exact (le_abs_self _).trans (norm_integral_dysonDeformedKernel_crossWindow_le t x s hε hD hC hBound)

end
end AggarwalHuang
