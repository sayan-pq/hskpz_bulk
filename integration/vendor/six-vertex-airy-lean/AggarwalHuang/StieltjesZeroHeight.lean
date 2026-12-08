import AggarwalHuang.StieltjesVerticalContinuity

/-!
# The zero-height part of the Stieltjes characteristic
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

theorem stieltjesHeightIntegral_le_of_verticalRoot_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {c E : ℝ} (hc : 0 < c) (h₀ : stieltjesVerticalRoot μ c E = 0) {v : ℝ} (hv : 0 < v) :
    stieltjesHeightIntegral μ E v ≤ c := by
  apply le_of_not_gt
  intro h
  have h' := stieltjesVerticalRoot_gt_of_height_gt hμ hc hv h
  rw [h₀] at h'
  exact hv.not_gt h'

theorem measure_singleton_eq_zero_of_verticalRoot_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {c E : ℝ} (hc : 0 < c) (h₀ : stieltjesVerticalRoot μ c E = 0) :
    μ {E} = 0 := by
  by_contra! hAtom
  let m := μ.real {E}
  have hm : 0 < m := ENNReal.toReal_pos hAtom (measure_ne_top _ _)
  let u := min 1 (m/(2*c))
  have hu : 0 < u := lt_min zero_lt_one (by positivity)
  let f (x : ℝ) := (stieltjesQuadraticDenominator (stieltjesSpectralPoint E u) x)⁻¹
  have hf := integrable_stieltjesHeightKernel μ E hu
  have hF (x : ℝ) : 0 ≤ f x := inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h := (setIntegral_le_integral (s := {E}) hf (ae_of_all _ hF)).trans
    (stieltjesHeightIntegral_le_of_verticalRoot_zero hμ hc h₀ hu)
  rw [integral_singleton] at h
  have he : f E = (u^2)⁻¹ := by
    simp only [f,stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im,
      sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  change m*f E ≤ c at h
  rw [he,← div_eq_mul_inv] at h
  have h₁ := (div_le_iff₀ (pow_pos hu 2)).mp h
  have h₂ : c*u^2 ≤ c*(m/(2*c)) :=
    mul_le_mul_of_nonneg_left ((show u^2 ≤ u from by
      rw [pow_two]
      exact mul_le_of_le_one_right hu.le (min_le_left _ _)).trans (min_le_right _ _)) hc.le
  have h₃ : c*(m/(2*c)) = m/2 := by field_simp [hc.ne']
  linarith only [h₁,h₂,h₃,hm]

set_option maxHeartbeats 850000 in
theorem integrable_stieltjesHeightKernel_zero_of_verticalRoot_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {c E : ℝ} (hc : 0 < c) (h₀ : stieltjesVerticalRoot μ c E = 0) :
    Integrable (fun x : ℝ => ((x-E)^2)⁻¹) μ ∧ stieltjesHeightIntegral μ E 0 ≤ c := by
  let v (j : ℕ) := ((j:ℝ)+1)⁻¹
  let f₀ (x : ℝ) := ((x-E)^2)⁻¹
  let f (j : ℕ) (x : ℝ) := ((x-E)^2+(v j)^2)⁻¹
  let F (j : ℕ) (x : ℝ) := ENNReal.ofReal (f j x)
  have hv (j : ℕ) : 0 < v j := by dsimp only [v]; positivity
  have hvT : Tendsto v atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hFMono : Monotone F := by
    intro i j hij x
    apply ENNReal.ofReal_le_ofReal
    have hV : v j ≤ v i := by
      dsimp only [v]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (add_le_add_left (Nat.cast_le.mpr hij) _)
    have hDen : (x-E)^2+(v j)^2 ≤ (x-E)^2+(v i)^2 :=
      add_le_add_right (pow_le_pow_left₀ (hv j).le hV 2) _
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hDen
  have hNonneg (j : ℕ) (x : ℝ) : 0 ≤ f j x :=
    inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hFmeas (j : ℕ) : Measurable (F j) := by
    have hP : Continuous (fun x : ℝ => (x-E)^2+v j^2) := by fun_prop
    exact hP.measurable.inv.ennreal_ofReal
  have hFint (j : ℕ) : (∫⁻ x, F j x ∂μ) ≤ ENNReal.ofReal c := by
    have he : (fun x => (stieltjesQuadraticDenominator (stieltjesSpectralPoint E (v j)) x)⁻¹) = f j := by
      funext x
      simp only [f,stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im]
    have hm := integrable_stieltjesHeightKernel μ E (hv j)
    rw [he] at hm
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ (hNonneg j)),← he]
    exact ENNReal.ofReal_le_ofReal (stieltjesHeightIntegral_le_of_verticalRoot_zero hμ hc h₀ (hv j))
  have hFpt (x : ℝ) : ENNReal.ofReal (f₀ x) ≤ ⨆ j, F j x := by
    by_cases hx : x = E
    · simp [hx,f₀]
    · have hX : (x-E)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx)
      have hCont : ContinuousAt (fun t : ℝ => ((x-E)^2+t^2)⁻¹) 0 := by
        have hD : Continuous (fun t : ℝ => (x-E)^2 + t^2) :=
          continuous_const.add (continuous_id.pow 2)
        exact hD.continuousAt.inv₀ (by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using hX)
      have hT : Tendsto (fun j => F j x) atTop (𝓝 (ENNReal.ofReal (f₀ x))) := by
        have h := (ENNReal.continuous_ofReal.continuousAt.comp hCont).tendsto.comp hvT
        simpa only [F,f,f₀,Function.comp_def,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using h
      exact le_of_tendsto hT (Eventually.of_forall fun j => le_iSup (fun j => F j x) j)
  have hBound : (∫⁻ x, ENNReal.ofReal (f₀ x) ∂μ) ≤ ENNReal.ofReal c := by
    refine (lintegral_mono hFpt).trans ?_
    rw [lintegral_iSup hFmeas hFMono]
    exact iSup_le hFint
  have hf₀ : Integrable f₀ μ := by
    refine ⟨((continuous_id.sub continuous_const).pow 2).measurable.inv.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he (x : ℝ) : ‖f₀ x‖ = f₀ x := Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))
    simp_rw [he]
    exact hBound.trans_lt ENNReal.ofReal_lt_top
  have h₀' (x : ℝ) : 0 ≤ f₀ x := inv_nonneg.mpr (sq_nonneg _)
  refine ⟨hf₀,?_⟩
  have hI : (∫ x, f₀ x ∂μ) ≤ c := by
    exact (ENNReal.ofReal_le_ofReal_iff hc.le).mp (by rwa [ofReal_integral_eq_lintegral_ofReal hf₀ (ae_of_all _ h₀')])
  simpa only [stieltjesHeightIntegral,stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,
    stieltjesSpectralPoint_im,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,f₀] using hI

end

end AggarwalHuang
