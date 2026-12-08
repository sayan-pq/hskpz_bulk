import AggarwalHuang.ConvolutionDensityCubicModulus
import AggarwalHuang.QuantileCoarseSpacingSmoothness

/-!
# Actual convolution quantile smoothness from coarse spacing and tails

All density regularity is derived from the actual Stieltjes
convolution. A sufficiently small coarse-spacing scale gives positive
density at the actual quantiles. On the resulting bounded open density
superlevel set, the proved Stieltjes estimates control every density
derivative and hence every inverse-quantile derivative.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

theorem exists_uniform_convolution_quantile_smoothness_of_coarse_spacing
    (n : ℕ) {β T A B W : ℝ} (hβ : 0 < β) (hT : 0 < T) (hA : 1 ≤ A)
    (hB : 0 ≤ B) (hW : 0 < W) :
    ∃ εmax > 0,∃ C > 0,∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
      {τ Rsource : ℝ} (hτ : 0 < τ),β ≤ τ → τ ≤ T →
      (∀ᵐ x : ℝ ∂μ,|x| ≤ Rsource) →
      let ν := semicircleFreeConvolutionMeasure μ hμ hτ
      let γ := upperTailQuantile (fun x => ν.real (Ici x))
      (∀ x : ℝ,ν.real (Ioi x) ≤ B*(max 1 (-x))^(3/2:ℝ)) →
      ∀ {lo hi ε : ℝ},0 < lo → hi ≤ ν.real univ → 0 < ε → ε ≤ εmax →
      (∀ y ∈ Icc lo hi,γ y ∈ Ioo (-A) A) →
      (∀ u ∈ Icc lo hi,∀ v ∈ Icc lo hi,ε ≤ |v-u| → |γ v-γ u| ≤ W*|v-u|) →
      ContDiffOn ℝ ((n:WithTop ℕ∞)+1) γ (Ioo lo (hi-ε)) ∧
        ∀ j ≤ n,∀ y ∈ Ioo lo (hi-ε),|iteratedDeriv (j+1) γ y| ≤ C := by
  obtain ⟨Ccubic,hCcubic,hCubic⟩ := exists_semicircle_density_cubic_derivative_bound hβ hT hA hB
  let εmax := (W⁻¹)^3/(6*Ccubic*W)
  have hεmax : 0 < εmax := by dsimp only [εmax]; positivity
  let η := 1/(2*W)
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨D,hD,hDensityDerivatives⟩ := exists_uniform_semicircle_density_derivatives_of_tail
    n hβ hT hA hB (half_pos hη)
  obtain ⟨C,hC,hQuantileDerivatives⟩ := exists_uniform_upperTailQuantile_derivative_bound_open
    n hD.le (half_pos hη)
  refine ⟨εmax,hεmax,C,hC,?_⟩
  intro μ _ hμ τ Rsource hτ hτLower hτUpper hSource ν γ hTail lo hi ε hLo hHi hε hεUpper hImage hCoarse
  let ρ := semicircleConvolutionDensity μ hμ hτ
  have hρ : Continuous ρ := continuous_semicircleConvolutionDensity μ hμ hτ
  have hInt : Integrable ρ volume := hρ.integrable_of_hasCompactSupport
    (hasCompactSupport_semicircleConvolutionDensity μ hμ hτ hSource)
  have hNonneg (x : ℝ) : 0 ≤ ρ x := semicircleConvolutionDensity_nonneg μ hμ hτ x
  have hν : ν=volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := rfl
  haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hSource
  obtain ⟨S,hVanish⟩ := exists_semicircleConvolutionDensity_vanishes μ hμ hτ hSource
  have hSupp : ∀ x ∉ Icc (-S) S,ρ x=0 := by
    intro x hx
    apply hVanish
    by_contra! h
    exact hx (abs_le.mp h.le)
  have hInverse : ∀ y ∈ Icc lo hi,ν.real (Ici (γ y))=y := by
    intro y hy
    exact density_tail_upperTailQuantile_inverse_on_positive_levels hρ hν hSupp
      (hLo.trans_le hy.1) (hy.2.trans hHi)
  have hLevels (y : ℝ) (hy : y ∈ Icc lo hi) :
      ({x : ℝ | y ≤ ν.real (Ici x)}).Nonempty ∧ BddAbove {x : ℝ | y ≤ ν.real (Ici x)} :=
    upperTailQuantile_levels_of_compact_support (density_support_zero hν hSupp)
      (hLo.trans_le hy.1) (hy.2.trans hHi)
  have hAnti : Antitone (fun x => ν.real (Ici x)) := by
    intro u v huv
    exact measureReal_mono (Ici_subset_Ici.mpr huv) (measure_ne_top _ _)
  have hγAnti : AntitoneOn γ (Icc lo hi) := by
    intro u hu v hv huv
    exact csSup_le_csSup (hLevels u hu).2 (hLevels v hv).1 (fun _ h => huv.trans h)
  have hScale : 3*Ccubic*(W*ε) ≤ (W⁻¹)^3/2 := by
    have hMult := mul_le_mul_of_nonneg_left hεUpper
      (by positivity : 0 ≤ 3*Ccubic*W)
    have hExact : (3*Ccubic*W)*εmax=(W⁻¹)^3/2 := by
      dsimp only [εmax]
      field_simp [hCcubic.ne',hW.ne']
      ring
    nlinarith only [hMult,hExact]
  have hCubic' := hCubic μ hμ hτ hτLower hτUpper hSource hTail
  have hLower : ∀ y ∈ Icc lo (hi-ε),η ≤ ρ (γ y) := by
    exact density_lower_on_inverse_quantile_band_of_coarse_spacing hρ hInt hNonneg hν
      hCcubic.le hW hε hCubic' hγAnti
      (fun y hy => ⟨(hImage y hy).1.le,(hImage y hy).2.le⟩) hInverse hCoarse hScale
  let U := {x : ℝ | η/2 < ρ x} ∩ Ioo (-A) A
  have hU : IsOpen U := (isOpen_lt continuous_const hρ).inter isOpen_Ioo
  have hBand : U ⊆ Icc (-A) A := fun _ hx => ⟨hx.2.1.le,hx.2.2.le⟩
  have hPositive : ∀ x ∈ U,η/2 ≤ ρ x := fun _ hx => hx.1.le
  have hDerivatives := hDensityDerivatives μ hμ hτ hτLower hτUpper hSource hTail U hU hBand hPositive
  have hMap : MapsTo γ (Ioo lo (hi-ε)) U := by
    intro y hy
    have hyBand : y ∈ Icc lo hi := ⟨hy.1.le,by linarith only [hy.2,hε]⟩
    refine ⟨?_,hImage y hyBand⟩
    have h := hLower y ⟨hy.1.le,hy.2.le⟩
    change η/2 < ρ (γ y)
    linarith only [h,hη]
  exact hQuantileDerivatives hU isOpen_Ioo hAnti hDerivatives hPositive
    (fun x _ => hasDerivAt_density_tail hρ hInt hNonneg hν x) hMap
    (fun y hy => hInverse y ⟨hy.1.le,by linarith only [hy.2,hε]⟩)

end
end AggarwalHuang
