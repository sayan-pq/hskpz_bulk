import AggarwalHuang.SpatialDensityLowerBound
import AggarwalHuang.TallDensityQuantileGaps
import AggarwalHuang.CompactSupportQuantileBounds

/-!
# Lower density from coarse inverse-quantile spacing

A positive level increment is exactly the density mass between its two
inverse quantiles. Coarse spacing supplies a point with density at least
the reciprocal spacing constant. The proved cubic density modulus then
propagates a quantitative lower bound to the endpoint quantile.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Topology

noncomputable section

theorem density_intervalIntegral_eq_tail_sub {ν : Measure ℝ} [IsFiniteMeasure ν]
    {ρ : ℝ → ℝ} (hInt : Integrable ρ volume) (hNonneg : ∀ t,0 ≤ ρ t)
    (hν : ν=volume.withDensity (fun t => ENNReal.ofReal (ρ t))) {u v : ℝ} (huv : u ≤ v) :
    (∫ t in u..v,ρ t)=ν.real (Ici u)-ν.real (Ici v) := by
  have hDiff : ν.real (Ici u)-ν.real (Ici v)=ν.real (Ico u v) := by
    have hSet : Ici u \ Ici v=Ico u v := by ext t; simp
    simp only [measureReal_def]
    rw [← hSet,measure_diff (Ici_subset_Ici.mpr huv) measurableSet_Ici.nullMeasurableSet
      (measure_ne_top _ _),ENNReal.toReal_sub_of_le (measure_mono (Ici_subset_Ici.mpr huv))
        (measure_ne_top _ _)]
  rw [hDiff,hν,measureReal_def,withDensity_apply _ measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal hInt.integrableOn (ae_of_all _ hNonneg),
    ENNReal.toReal_ofReal (integral_nonneg hNonneg),intervalIntegral.integral_of_le huv]
  exact (setIntegral_congr_set (Ico_ae_eq_Ioc (μ:=volume))).symm

theorem density_lower_at_inverse_quantile_of_coarse_spacing
    {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ γ : ℝ → ℝ}
    (hρ : Continuous ρ) (hInt : Integrable ρ volume) (hNonneg : ∀ t,0 ≤ ρ t)
    (hν : ν=volume.withDensity (fun t => ENNReal.ofReal (ρ t)))
    {a b C R ε y : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hε : 0 < ε)
    (hd : ∀ t ∈ Icc a b,0 < ρ t →
      DifferentiableAt ℝ ρ t ∧ |deriv ρ t| ≤ C/(ρ t)^2)
    (hOrder : γ (y+ε) ≤ γ y) (hy : γ y ∈ Icc a b) (hyε : γ (y+ε) ∈ Icc a b)
    (hInverse : ν.real (Ici (γ y))=y) (hInverseε : ν.real (Ici (γ (y+ε)))=y+ε)
    (hSpacing : |γ (y+ε)-γ y| ≤ R*ε)
    (hScale : 3*C*(R*ε) ≤ (R⁻¹)^3/2) :
    1/(2*R) ≤ ρ (γ y) := by
  have hLength : γ y-γ (y+ε) ≤ R*ε := by
    simpa only [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hOrder)] using hSpacing
  have hMass : (∫ t in γ (y+ε)..γ y,ρ t)=ε := by
    rw [density_intervalIntegral_eq_tail_sub hInt hNonneg hν hOrder,hInverseε,hInverse]
    ring
  have hSub : Icc (γ (y+ε)) (γ y) ⊆ Icc a b :=
    fun _ ht => ⟨hyε.1.trans ht.1,ht.2.trans hy.2⟩
  have hNear : ∀ t ∈ Icc (γ (y+ε)) (γ y),|γ y-t| ≤ R*ε := by
    intro t ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (sub_le_sub_left ht.1 _).trans hLength
  have hLower := density_lower_of_short_quantile_interval hρ hC (fun t _ => hNonneg t)
    hd hR hε hOrder hSub hy hLength hMass hNear hScale
  simpa only [one_div,div_eq_mul_inv,mul_inv_rev,one_mul] using hLower

theorem density_lower_on_inverse_quantile_band_of_coarse_spacing
    {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ γ : ℝ → ℝ}
    (hρ : Continuous ρ) (hInt : Integrable ρ volume) (hNonneg : ∀ t,0 ≤ ρ t)
    (hν : ν=volume.withDensity (fun t => ENNReal.ofReal (ρ t)))
    {a b C R ε₀ lo hi : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hε₀ : 0 < ε₀)
    (hd : ∀ t ∈ Icc a b,0 < ρ t →
      DifferentiableAt ℝ ρ t ∧ |deriv ρ t| ≤ C/(ρ t)^2)
    (hAnti : AntitoneOn γ (Icc lo hi)) (hImage : ∀ y ∈ Icc lo hi,γ y ∈ Icc a b)
    (hInverse : ∀ y ∈ Icc lo hi,ν.real (Ici (γ y))=y)
    (hCoarse : ∀ u ∈ Icc lo hi,∀ v ∈ Icc lo hi,ε₀ ≤ |v-u| →
      |γ v-γ u| ≤ R*|v-u|)
    (hScale : 3*C*(R*ε₀) ≤ (R⁻¹)^3/2) :
    ∀ y ∈ Icc lo (hi-ε₀),1/(2*R) ≤ ρ (γ y) := by
  intro y hy
  have hyBand : y ∈ Icc lo hi := ⟨hy.1,by linarith only [hy.2,hε₀]⟩
  have hyεBand : y+ε₀ ∈ Icc lo hi := ⟨by linarith only [hy.1,hε₀],by linarith only [hy.2]⟩
  have hGap : |(y+ε₀)-y|=ε₀ := by rw [add_sub_cancel_left,abs_of_pos hε₀]
  apply density_lower_at_inverse_quantile_of_coarse_spacing hρ hInt hNonneg hν hC hR hε₀ hd
    (hAnti hyBand hyεBand (by linarith only [hε₀])) (hImage y hyBand) (hImage (y+ε₀) hyεBand)
    (hInverse y hyBand) (hInverse (y+ε₀) hyεBand) _ hScale
  simpa only [hGap] using hCoarse y hyBand (y+ε₀) hyεBand (by rw [hGap])

/-- The actual upper-tail quantiles of a compactly supported density
satisfy the lower density estimate. Their inverse-tail, ordering, and
spatial image properties are proved from the measure itself. -/
theorem density_lower_at_upperTailQuantile_of_coarse_spacing
    {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hInt : Integrable ρ volume) (hNonneg : ∀ t,0 ≤ ρ t)
    (hν : ν=volume.withDensity (fun t => ENNReal.ofReal (ρ t)))
    {a b C R ε₀ lo hi : ℝ} (hSupp : ∀ t ∉ Icc a b,ρ t=0)
    (hC : 0 ≤ C) (hR : 0 < R) (hε₀ : 0 < ε₀) (hLo : 0 < lo) (hHi : hi ≤ ν.real univ)
    (hd : ∀ t ∈ Icc a b,0 < ρ t →
      DifferentiableAt ℝ ρ t ∧ |deriv ρ t| ≤ C/(ρ t)^2)
    (hCoarse : ∀ u ∈ Icc lo hi,∀ v ∈ Icc lo hi,ε₀ ≤ |v-u| →
      |upperTailQuantile (fun t => ν.real (Ici t)) v-
        upperTailQuantile (fun t => ν.real (Ici t)) u| ≤ R*|v-u|)
    (hScale : 3*C*(R*ε₀) ≤ (R⁻¹)^3/2) :
    ∀ y ∈ Icc lo (hi-ε₀),
      1/(2*R) ≤ ρ (upperTailQuantile (fun t => ν.real (Ici t)) y) := by
  let γ := upperTailQuantile (fun t => ν.real (Ici t))
  have hSupport : ν (Icc a b)ᶜ=0 := density_support_zero hν hSupp
  have hLevels (y : ℝ) (hy : y ∈ Icc lo hi) :
      ({t : ℝ | y ≤ ν.real (Ici t)}).Nonempty ∧ BddAbove {t : ℝ | y ≤ ν.real (Ici t)} :=
    upperTailQuantile_levels_of_compact_support hSupport (hLo.trans_le hy.1) (hy.2.trans hHi)
  obtain ⟨D,hD⟩ := (isCompact_Icc.image hρ).bddAbove
  have hBound : ∀ t,ρ t ≤ max 0 D := by
    intro t
    by_cases ht : t ∈ Icc a b
    · exact (hD (mem_image_of_mem ρ ht)).trans (le_max_right _ _)
    · rw [hSupp t ht]
      exact le_max_left _ _
  have hTailContinuous := boundedDensity_tail_continuous hν (le_max_left 0 D) hBound
  apply density_lower_on_inverse_quantile_band_of_coarse_spacing hρ hInt hNonneg hν hC hR hε₀ hd
  · intro u hu v hv huv
    exact csSup_le_csSup (hLevels u hu).2 (hLevels v hv).1 (fun _ h => huv.trans h)
  · intro y hy
    exact upperTailQuantile_mem_Icc_of_measure_support hSupport (hLo.trans_le hy.1) (hy.2.trans hHi)
  · intro y hy
    exact upperTailQuantile_attains_level hTailContinuous (hLevels y hy).1 (hLevels y hy).2
  · exact hCoarse
  · exact hScale

end
end AggarwalHuang
