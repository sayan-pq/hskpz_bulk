import AggarwalHuang.StieltjesConvolutionMass
import AggarwalHuang.TallRectangleDensityRegularity

/-!
# Actual semicircle-convolution quantiles and their tail identities
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem continuous_measureReal_Ici_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun s : ℝ => μ.real (Ici s)) := by
  have hEq (s : ℝ) : μ.real (Ici s) = ∫ x : ℝ, (Ici s).indicator (fun _ => (1:ℝ)) x ∂μ := by
    rw [integral_indicator measurableSet_Ici,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  simp_rw [hEq]
  apply continuous_iff_continuousAt.mpr
  intro s
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun a => ((measurable_const.indicator measurableSet_Ici).aestronglyMeasurable))
    (Eventually.of_forall fun a => ae_of_all _ fun x => ?_) (integrable_const _) ?_
  · by_cases hx : x ∈ Ici a <;> simp [hx]
  · have hN : ∀ᵐ x : ℝ ∂μ, x ≠ s := by
      apply ae_iff.mpr
      simp
    filter_upwards [hN] with x hx
    by_cases hsx : s < x
    · have hN : ∀ᶠ a in 𝓝 s, a < x := Iio_mem_nhds hsx
      apply tendsto_const_nhds.congr'
      filter_upwards [hN] with a ha
      rw [indicator_of_mem (show x ∈ Ici a from ha.le),indicator_of_mem (show x ∈ Ici s from hsx.le)]
    · have hxs : x < s := lt_of_le_of_ne (le_of_not_gt hsx) hx
      have hN : ∀ᶠ a in 𝓝 s, x < a := Ioi_mem_nhds hxs
      apply tendsto_const_nhds.congr'
      filter_upwards [hN] with a ha
      rw [indicator_of_notMem (show x ∉ Ici a from ha.not_ge),indicator_of_notMem (show x ∉ Ici s from hxs.not_ge)]

theorem measureReal_Ici_upperTailQuantile_eq
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ] {a b r : ℝ}
    (hSupport : μ (Icc a b)ᶜ = 0) (hr : 0 < r) (hMass : r < μ.real univ) :
    μ.real (Ici (upperTailQuantile (fun s => μ.real (Ici s)) r)) = r := by
  let T (s : ℝ) := μ.real (Ici s)
  let S := {s : ℝ | r ≤ T s}
  obtain ⟨hNon,hBdd⟩ := upperTailQuantile_levels_of_compact_support hSupport hr hMass.le
  have hC := continuous_measureReal_Ici_of_noAtoms μ
  have hMem : sSup S ∈ S := (isClosed_le continuous_const hC).csSup_mem hNon hBdd
  change T (sSup S) = r
  apply le_antisymm _ hMem
  by_contra! h
  have hN : ∀ᶠ s in 𝓝 (sSup S), r < T s := hC.continuousAt.eventually (Ioi_mem_nhds h)
  have hRight : ∀ᶠ s : ℝ in 𝓝[>] (sSup S), s ∈ Ioi (sSup S) := self_mem_nhdsWithin
  have hVal : ∀ᶠ s : ℝ in 𝓝[>] (sSup S), r < T s := mem_nhdsWithin_of_mem_nhds hN
  obtain ⟨s,hs,hS⟩ := (hRight.and hVal).exists
  exact hs.not_ge (le_csSup hBdd hS.le)

theorem noAtoms_semicircleFreeConvolutionMeasure
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    NullSingletonClass (semicircleFreeConvolutionMeasure μ hμ hτ) := inferInstanceAs
      (NullSingletonClass (volume.withDensity (fun x => ENNReal.ofReal (semicircleConvolutionDensity μ hμ hτ x))))

theorem semicircleFreeConvolutionMeasure_quantile_tail
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R r : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (hr : 0 < r) (hMass : r < μ.real univ) :
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    ν.real (Ici (upperTailQuantile (fun s => ν.real (Ici s)) r)) = r := by
  intro ν
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  letI : NullSingletonClass ν := noAtoms_semicircleFreeConvolutionMeasure μ hμ hτ
  obtain ⟨S,hS⟩ := ae_supportBound_semicircleFreeConvolutionMeasure μ hμ hτ hR
  have hBound : ν (Icc (-S) S)ᶜ = 0 := by
    apply ae_iff.mp
    exact hS.mono fun x hx => abs_le.mp hx
  apply measureReal_Ici_upperTailQuantile_eq hBound hr
  change r < (ν univ).toReal
  rw [show ν univ = μ univ from semicircleFreeConvolutionMeasure_univ μ hμ hτ hR]
  exact hMass

end
end AggarwalHuang
