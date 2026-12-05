module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Real quantiles on a shared uniform sample -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

abbrev UnitUniformSample := ↥(Ioo (0 : ℝ) 1)

/-- Uniform probability on the open unit interval. -/
noncomputable def unitUniform : Measure UnitUniformSample :=
  volume.comap Subtype.val

private theorem measurableEmbedding_unitUniform :
    MeasurableEmbedding (Subtype.val : UnitUniformSample → ℝ) :=
  MeasurableEmbedding.subtypeVal measurableSet_Ioo

instance : IsProbabilityMeasure unitUniform where
  measure_univ := by
    rw [unitUniform, measurableEmbedding_unitUniform.comap_apply, Set.image_univ,
      Subtype.range_coe_subtype]
    change volume (Ioo (0 : ℝ) 1) = 1
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

theorem unitUniform_ae_ne (x : ℝ) : ∀ᵐ u : UnitUniformSample ∂unitUniform, (u : ℝ) ≠ x := by
  rw [ae_iff]
  push Not
  rw [unitUniform, measurableEmbedding_unitUniform.comap_apply]
  exact measure_mono_null (by rintro _ ⟨u,hu,rfl⟩; exact hu) (measure_singleton x)

/-- The left quantile of a real law, evaluated at a probability strictly between zero and one. -/
noncomputable def quantile (μ : Measure ℝ) (u : UnitUniformSample) : ℝ :=
  sInf {x | (u : ℝ) ≤ cdf μ x}

theorem quantile_le_iff (μ : Measure ℝ) (u : UnitUniformSample) (x : ℝ) :
    quantile μ u ≤ x ↔ (u : ℝ) ≤ cdf μ x := by
  let upper := {z | (u : ℝ) ≤ cdf μ z}
  have hnonempty : upper.Nonempty := by
    obtain ⟨z, hz⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt u.2.2).exists
    exact ⟨z, hz.le⟩
  have hbounded : BddBelow upper := by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const u.2.1).exists
    refine ⟨y, fun z hz ↦ le_of_not_gt fun hzy ↦ ?_⟩
    exact (not_le_of_gt hy) (le_trans hz (monotone_cdf μ hzy.le))
  have hquantile : (u : ℝ) ≤ cdf μ (sInf upper) := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] (sInf upper)) continuousWithinAt_const
      (continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous _)) ?_
    apply eventually_nhdsWithin_of_forall
    intro y hy
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hnonempty hy
    exact le_trans hz (monotone_cdf μ hzy.le)
  change sInf upper ≤ x ↔ x ∈ upper
  exact ⟨fun hx ↦ hquantile.trans (monotone_cdf μ hx), csInf_le hbounded⟩

theorem measurable_quantile (μ : Measure ℝ) : Measurable (quantile μ) := by
  refine measurable_of_Iic fun x ↦ ?_
  have h : quantile μ ⁻¹' Iic x = Subtype.val ⁻¹' Iic (cdf μ x) := by
    ext u
    exact quantile_le_iff μ u x
  rw [h]
  exact measurable_subtypeVal measurableSet_Iic

/-- A pointwise larger CDF gives a pointwise smaller quantile on the same uniform sample. -/
theorem quantile_le_of_cdf_le {μ ν : Measure ℝ} (h : ∀ x, cdf ν x ≤ cdf μ x)
    (u : UnitUniformSample) : quantile μ u ≤ quantile ν u := by
  rw [quantile_le_iff]
  exact ((quantile_le_iff ν u _).mp le_rfl).trans (h _)

theorem map_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    unitUniform.map (quantile μ) = μ := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic, unitUniform,
    measurableEmbedding_unitUniform.comap_apply, ← ofReal_cdf]
  have himage : Subtype.val '' (quantile μ ⁻¹' Iic x) = Ioo 0 1 ∩ Iic (cdf μ x) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, (quantile_le_iff μ u x).mp hu⟩
    · rintro ⟨hu, hy⟩
      exact ⟨⟨y, hu⟩, (quantile_le_iff μ ⟨y, hu⟩ x).mpr hy, rfl⟩
  rw [himage]
  calc
    volume (Ioo 0 1 ∩ Iic (cdf μ x)) = volume (Ioc 0 (cdf μ x)) := by
      apply measure_congr
      filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := 0) (b := 1)] with y hy
      change (y ∈ Ioo 0 1 ∧ y ≤ cdf μ x) ↔ (0 < y ∧ y ≤ cdf μ x)
      rw [hy]
      constructor
      · exact fun h ↦ ⟨h.1.1, h.2⟩
      · exact fun h ↦ ⟨⟨h.1, h.2.trans (cdf_le_one μ x)⟩, h.2⟩
    _ = ENNReal.ofReal (cdf μ x) := by rw [Real.volume_Ioc, sub_zero]

end HalfSpaceKPZ.Polymer
