import AggarwalHuang.ReciprocalDepthRectangle

/-!
# Reciprocal distance to the two edges of a support interval

The truncated reciprocal minimum is bounded in integral by the sum of
the two reciprocal edge depths. Its product gives the logarithmic-square
bound needed for the separated kernel sectors in the count variance.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem integrableOn_inv_minDepth {a b δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun x : ℝ => (min (x-a) (b-x))⁻¹) (Ioc (a+δ) (b-δ)) volume := by
  have hC : ContinuousOn (fun x : ℝ => (min (x-a) (b-x))⁻¹) (Icc (a+δ) (b-δ)) :=
    ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id)).continuousOn.inv₀ fun x hx => by
        have hFirst : 0 < x-a := by linarith only [hx.1,hδ]
        have hSecond : 0 < b-x := by linarith only [hx.2,hδ]
        exact (lt_min hFirst hSecond).ne'
  exact hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The reciprocal minimum has at most two edge logarithms after a
positive cutoff at both endpoints. -/
theorem integral_Ioc_inv_minDepth_le {a b δ : ℝ} (hδ : 0 < δ) (hWidth : 2*δ ≤ b-a) :
    (∫ x in Ioc (a+δ) (b-δ),(min (x-a) (b-x))⁻¹) ≤
      2*Real.log ((b-a)/δ) := by
  have hOrder : a+δ ≤ b-δ := by linarith only [hWidth]
  have hLeft : IntegrableOn (fun x : ℝ => (x-a)⁻¹) (Ioc (a+δ) (b-δ)) volume := by
    exact ((continuousOn_id.sub continuousOn_const).inv₀
      (fun x hx => (show 0 < x-a by linarith only [hx.1,hδ]).ne')).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hRight : IntegrableOn (fun x : ℝ => (b-x)⁻¹) (Ioc (a+δ) (b-δ)) volume :=
    integrableOn_inv_depth (by linarith only [hδ])
  have hPoint (x : ℝ) (hx : x ∈ Ioc (a+δ) (b-δ)) :
      (min (x-a) (b-x))⁻¹ ≤ (x-a)⁻¹+(b-x)⁻¹ := by
    have hFirst : 0 ≤ (x-a)⁻¹ := inv_nonneg.mpr (by linarith only [hx.1,hδ])
    have hSecond : 0 ≤ (b-x)⁻¹ := inv_nonneg.mpr (by linarith only [hx.2,hδ])
    rcases le_total (x-a) (b-x) with h | h
    · rw [min_eq_left h]
      linarith only [hSecond]
    · rw [min_eq_right h]
      linarith only [hFirst]
  have hCompare := setIntegral_mono_on (integrableOn_inv_minDepth hδ) (hLeft.add hRight)
    measurableSet_Ioc hPoint
  have hLeftEq : (∫ x in Ioc (a+δ) (b-δ),(x-a)⁻¹)=Real.log ((b-a-δ)/δ) := by
    rw [← intervalIntegral.integral_of_le hOrder,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹) a]
    have hStart : a+δ-a=δ := by ring
    have hEnd : b-δ-a=b-a-δ := by ring
    rw [hStart,hEnd,integral_inv_of_pos hδ (by linarith only [hWidth,hδ])]
  have hRightEq : (∫ x in Ioc (a+δ) (b-δ),(b-x)⁻¹)=Real.log ((b-a-δ)/δ) := by
    rw [integral_Ioc_inv_depth hOrder (by linarith only [hδ])]
    congr 1
    ring
  simp only [Pi.add_apply] at hCompare
  rw [integral_add hLeft hRight,hLeftEq,hRightEq] at hCompare
  have hLog : Real.log ((b-a-δ)/δ) ≤ Real.log ((b-a)/δ) :=
    Real.log_le_log (div_pos (by linarith only [hWidth,hδ]) hδ)
      (div_le_div_of_nonneg_right (by linarith only [hδ]) hδ.le)
  linarith only [hCompare,hLog]

/-- The product reciprocal-depth majorant is integrable on the entire
truncated support square and has a uniform logarithmic-square bound. -/
theorem integrable_reciprocalMinDepthRectangle_and_integral_le
    {a b δ C : ℝ} (hδ : 0 < δ) (hWidth : 2*δ ≤ b-a) (hC : 0 ≤ C) :
    let S := Ioc (a+δ) (b-δ) ×ˢ Ioc (a+δ) (b-δ)
    IntegrableOn (fun p : ℝ×ℝ => C/((min (p.1-a) (b-p.1))*(min (p.2-a) (b-p.2))))
      S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S,C/((min (p.1-a) (b-p.1))*(min (p.2-a) (b-p.2)))
        ∂((volume : Measure ℝ).prod volume)) ≤ 4*C*Real.log ((b-a)/δ)^2 := by
  intro S
  let f (x : ℝ) := (min (x-a) (b-x))⁻¹
  have hI : IntegrableOn f (Ioc (a+δ) (b-δ)) volume := integrableOn_inv_minDepth hδ
  have hEq (p : ℝ×ℝ) : C/((min (p.1-a) (b-p.1))*(min (p.2-a) (b-p.2)))=
      C*(f p.1*f p.2) := by simp only [f,div_eq_mul_inv,mul_inv]
  have hNon : 0 ≤ ∫ x in Ioc (a+δ) (b-δ),f x := by
    apply integral_nonneg_of_ae
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      inv_nonneg.mpr (le_min (by linarith only [hx.1,hδ]) (by linarith only [hx.2,hδ]))
  have hBound : (∫ x in Ioc (a+δ) (b-δ),f x) ≤ 2*Real.log ((b-a)/δ) :=
    integral_Ioc_inv_minDepth_le hδ hWidth
  have hSquare := mul_self_le_mul_self hNon hBound
  constructor
  · dsimp only [S,IntegrableOn]
    rw [← Measure.prod_restrict]
    simpa only [← hEq] using (hI.mul_prod hI).const_mul C
  · dsimp only [S]
    simp_rw [hEq]
    rw [integral_const_mul,setIntegral_prod_mul f f]
    have h := mul_le_mul_of_nonneg_left hSquare hC
    nlinarith only [h]

/-- A kernel bound on any measurable part of the truncated support
square gives the same logarithmic-square integral estimate. -/
theorem norm_integral_on_subset_reciprocalMinDepthRectangle_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ×ℝ → V) {a b δ C : ℝ} (hδ : 0 < δ) (hWidth : 2*δ ≤ b-a) (hC : 0 ≤ C)
    {R : Set (ℝ×ℝ)} (hR : MeasurableSet R)
    (hSubset : R ⊆ Ioc (a+δ) (b-δ) ×ˢ Ioc (a+δ) (b-δ))
    (hBound : ∀ p ∈ R,‖F p‖ ≤ C/((min (p.1-a) (b-p.1))*(min (p.2-a) (b-p.2)))) :
    ‖∫ p in R,F p ∂((volume : Measure ℝ).prod volume)‖ ≤
      4*C*Real.log ((b-a)/δ)^2 := by
  obtain ⟨hI,hIntegral⟩ := integrable_reciprocalMinDepthRectangle_and_integral_le hδ hWidth hC
  have hNon : ∀ᵐ p ∂(((volume : Measure ℝ).prod volume).restrict
      (Ioc (a+δ) (b-δ) ×ˢ Ioc (a+δ) (b-δ))),
      0 ≤ C/((min (p.1-a) (b-p.1))*(min (p.2-a) (b-p.2))) := by
    refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp => ?_
    exact div_nonneg hC (mul_nonneg
      (le_min (by linarith only [hp.1.1,hδ]) (by linarith only [hp.1.2,hδ]))
      (le_min (by linarith only [hp.2.1,hδ]) (by linarith only [hp.2.2,hδ])))
  have hNorm := norm_integral_le_of_norm_le (hI.mono_set hSubset)
    ((ae_restrict_mem hR).mono hBound)
  exact hNorm.trans ((setIntegral_mono_set hI hNon (ae_of_all _ hSubset)).trans hIntegral)

/-- A bounded support width gives a bound depending only on the
microscopic cutoff. -/
theorem norm_integral_on_subset_reciprocalMinDepthRectangle_le_width_six
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ×ℝ → V) {a b δ C : ℝ} (hδ : 0 < δ) (hWidth : 2*δ ≤ b-a)
    (hSix : b-a ≤ 6) (hC : 0 ≤ C) {R : Set (ℝ×ℝ)} (hR : MeasurableSet R)
    (hSubset : R ⊆ Ioc (a+δ) (b-δ) ×ˢ Ioc (a+δ) (b-δ))
    (hBound : ∀ p ∈ R,‖F p‖ ≤ C/((min (p.1-a) (b-p.1))*(min (p.2-a) (b-p.2)))) :
    ‖∫ p in R,F p ∂((volume : Measure ℝ).prod volume)‖ ≤
      4*C*Real.log (6/δ)^2 := by
  have hLogNon : 0 ≤ Real.log ((b-a)/δ) := Real.log_nonneg
    ((le_div_iff₀ hδ).mpr (by linarith only [hWidth,hδ]))
  have hLog : Real.log ((b-a)/δ) ≤ Real.log (6/δ) :=
    Real.log_le_log (div_pos (by linarith only [hWidth,hδ]) hδ)
      (div_le_div_of_nonneg_right hSix hδ.le)
  have hSquare := pow_le_pow_left₀ hLogNon hLog 2
  exact (norm_integral_on_subset_reciprocalMinDepthRectangle_le F hδ hWidth hC hR hSubset hBound).trans
    (mul_le_mul_of_nonneg_left hSquare (by positivity))

end
end AggarwalHuang
