import AggarwalHuang.DysonBandLowHeightGradient
import AggarwalHuang.DysonBandSteepMorseEndpoint
import AggarwalHuang.DysonGlobalSteepHeight

/-!
# Constructed global steep branches with uniform height in a phase band
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dyson_band_global_steep_branch_height_lower_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2) (hσ : σ=1 ∨ σ= -1)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    (hEndpoint : Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) (q : Ioi (0:ℝ)) :
    (Real.sqrt t/4)*Real.exp (-4*q.val) ≤ (W q).im := by
  let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  let Z := positiveCurveExtension W s
  let y := fun r : ℝ => (Z r).im
  have hσAbs : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hσNe : σ ≠ 0 := abs_pos.mp (by rw [hσAbs]; norm_num)
  have hCont : ContinuousOn Z (Ioi (0:ℝ)) := continuousOn_positiveCurveExtension_Ioi W s
  have hYCont : ContinuousOn y (Ioi (0:ℝ)) := Complex.continuous_im.comp_continuousOn hCont
  have hYPos (r : ℝ) (hr : 0 < r) : 0 < y r := by
    change 0 < (positiveCurveExtension W s r).im
    rw [positiveCurveExtension_of_pos W s hr]
    exact hUpper ⟨r,hr⟩
  have hP (r : ℝ) (hr : 0 < r) : P (Z r)=P s+(r:ℂ)*(σ:ℂ) := by
    change P (positiveCurveExtension W s r)=_
    rw [positiveCurveExtension_of_pos W s hr]
    exact hPhase ⟨r,hr⟩
  have hOff (r : ℝ) (hr : 0 < r) : Z r ≠ s := by
    intro he
    have h := hP r hr
    rw [he] at h
    have hProd : (r:ℂ)*(σ:ℂ)=0 := add_left_cancel (by simpa only [add_zero] using h.symm)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.ofReal_ne_zero.mpr hσNe) hProd
  have hLowDerivative (r : ℝ) (hr : 0 < r) (hLow : y r ≤ Real.sqrt t/4) :
      ∃ d : ℝ,HasDerivWithinAt y d (Ioi r) r ∧ |d| ≤ 4*y r := by
    have hActualPhase : |(P (Z r)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := by
      rw [hP r hr]
      simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
        zero_mul,mul_zero,add_zero] using hBand
    have hQuarter := quarter_le_im_mul_norm_deriv_phase_of_phaseBand_small_im x ht (hYPos r hr)
      hLow (dysonGraphEdge t x u v) k hActualPhase
    have hNorm : 0 < ‖deriv P (Z r)‖ := by
      change (1/4:ℝ) ≤ y r*‖deriv P (Z r)‖ at hQuarter
      nlinarith only [hQuarter,hYPos r hr,norm_nonneg (deriv P (Z r))]
    have hCurve : HasDerivAt Z ((σ:ℂ)*(deriv P (Z r))⁻¹) r := by
      apply hasDerivAt_finiteDysonPhase_lift x ht hv hMass
        (hCont.continuousAt (isOpen_Ioi.mem_nhds hr)) (hYPos r hr) (hOff r hr) (P s) (σ:ℂ)
      filter_upwards [Ioi_mem_nhds hr] with a ha
      exact hP a ha
    have hHeight : HasDerivAt y (((σ:ℂ)*(deriv P (Z r))⁻¹).im) r :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hCurve
    refine ⟨_,hHeight.hasDerivWithinAt,(Complex.abs_im_le_norm _).trans ?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hσAbs,norm_inv,one_mul]
    apply (inv_le_iff_one_le_mul₀ hNorm).mpr
    nlinarith only [hQuarter]
  have hYLimit : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 v) := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_positiveCurveExtension_nhdsGT W s hEndpoint)
    simpa only [y,Z,s,stieltjesSpectralPoint_im,Function.comp_def] using h
  have hStart : Real.sqrt t/4 < v := by
    by_contra! hSmall
    have hLow := quarter_le_height_mul_norm_deriv_phase_of_phaseBand_small_height x ht hv hSmall
      (dysonGraphEdge t x u v) k hBand
    have hZero : deriv P s=0 :=
      (deriv_finiteDysonPhase_eq_zero_iff_eq_saddle x ht hv hMass
        (by simpa only [y,Z,s,stieltjesSpectralPoint_im,Function.comp_def] using hv)).mpr rfl
    change (1/4:ℝ) ≤ v*‖deriv P s‖ at hLow
    rw [hZero,norm_zero,mul_zero] at hLow
    norm_num at hLow
  have hBound := height_exp_lower_bound_of_positive_endpoint_limit
    (by positivity : 0 < Real.sqrt t/4) (by norm_num : (0:ℝ) ≤ 4) q.prop hStart hYCont hYPos hYLimit hLowDerivative
  simpa only [y,Z,positiveCurveExtension_of_pos W s q.prop] using hBound


theorem exists_dyson_band_global_steep_branch_with_height {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (hσ : σ=1 ∨ σ= -1) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ), (∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s+(q.val:ℂ)*(σ:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      (∀ q,(Real.sqrt t/4)*Real.exp (-4*q.val) ≤ (W q).im) := by
  intro P s
  obtain ⟨W,hUpper,hPhase,hInj,hEndpoint⟩ :=
    exists_dyson_band_global_steep_branch_with_endpoint x ht hv hMass k hBand hσ
  exact ⟨W,hUpper,hPhase,hInj,hEndpoint,fun q =>
    dyson_band_global_steep_branch_height_lower_bound x ht hv hMass k hBand.le hσ W hUpper hPhase hEndpoint q⟩

end
end AggarwalHuang
