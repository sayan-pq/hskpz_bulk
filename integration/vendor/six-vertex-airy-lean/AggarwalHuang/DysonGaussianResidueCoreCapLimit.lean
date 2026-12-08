import AggarwalHuang.DysonGaussianResidueCoreCap

/-! # Gaussian residue cap errors vanish in genuine joint L1 on every fixed core -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_gaussian_residue_core_cap_l1_tendsto_zero {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ))
    (a b : ℝ) (S V τ : ℝ → ℂ) (hS : Continuous S) (hV : Continuous V)
    (hτ : Measurable τ) (hτBound : ∀ r,‖τ r‖ ≤ 1) (e : Bool) :
    (∀ᶠ q in atTop,IntegrableOn (gaussianResidueCoreCapKernel x t E S V τ e (Z q).re)
      (Icc a b ×ˢ Icc (0:ℝ) (Z q).im) ((volume : Measure ℝ).prod volume)) ∧
    Tendsto (fun q => ∫ p in Icc a b ×ˢ Icc (0:ℝ) (Z q).im,
      ‖gaussianResidueCoreCapKernel x t E S V τ e (Z q).re p‖ ∂((volume : Measure ℝ).prod volume))
      atTop (𝓝 0) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let C := ∫ r in Icc a b,‖V r‖*‖F (S r)‖
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    (Complex.continuous_re.comp hS).continuousOn
  have hCore (r : ℝ) (hr : r ∈ Icc a b) : |(S r).re| ≤ B := by
    simpa only [Function.comp_def,Real.norm_eq_abs] using hB r hr
  have hReal := tendsto_abs_re_shifted_ascent_atTop x ht E offset Z hUpper hPhase
  have hHeight := tendsto_shifted_dyson_ascent_height_zero x ht E offset Z hUpper hPhase
  have hQ : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  have hBounds : ∀ᶠ q in atTop,
      IntegrableOn (gaussianResidueCoreCapKernel x t E S V τ e (Z q).re)
        (Icc a b ×ˢ Icc (0:ℝ) (Z q).im) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Icc a b ×ˢ Icc (0:ℝ) (Z q).im,
        ‖gaussianResidueCoreCapKernel x t E S V τ e (Z q).re p‖ ∂((volume : Measure ℝ).prod volume)) ≤ C*(Z q).im := by
    filter_upwards [hReal.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1),
      hReal.eventually_ge_atTop (B+1),hQ.eventually_ge_atTop (-offset.re)] with q hFar hSep hLarge
    have hEnd : verticalLinePoint (Z q).re (Z q).im=Z q := Complex.re_add_im _
    have hP : 0 ≤ (finiteDysonPhase t E x (verticalLinePoint (Z q).re (Z q).im)).re := by
      rw [hEnd,hPhase q]
      simp only [Complex.add_re,Complex.ofReal_re]
      linarith only [hLarge]
    exact dyson_gaussian_residue_core_cap_integrable_bound x ht (hUpper q) hSource hFar hP
      S V τ hS hV hτ hτBound hCore hSep e
  refine ⟨hBounds.mono (fun _ h => h.1),?_⟩
  have hLimit : Tendsto (fun q => C*(Z q).im) atTop (𝓝 0) := by
    simpa only [mul_zero] using hHeight.const_mul C
  exact squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _)))
    (hBounds.mono (fun _ h => h.2)) hLimit

end
end AggarwalHuang
