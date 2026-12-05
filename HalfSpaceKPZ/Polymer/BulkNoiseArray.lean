module

public import HalfSpaceKPZ.Polymer.LogGammaEnvironment
public import HalfSpaceKPZ.Polymer.LogGammaMoments
import Mathlib.Tactic.FieldSimp

/-! # The bulk triangular array of the coupled log-gamma polymers -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The noise in (2.11) read from the shared bulk weight at a lattice site. -/
@[expose] noncomputable def bulkNoise (N : ℕ) (p : Site) (ω : Environment) : ℝ :=
  latticeBulkWeight N (bulkWeight ω p)

theorem measurable_bulkNoise (N : ℕ) (p : Site) : Measurable (bulkNoise N p) :=
  (measurable_latticeBulkWeight N).comp (measurable_environment_bulkWeight p)

theorem iIndepFun_bulkNoise (N : ℕ) : iIndepFun (bulkNoise N) (environmentLaw (latticeTheta N)) := by
  have hθ : 0 < latticeTheta (N : ℝ) := by unfold latticeTheta; positivity
  have h := (iIndepFun_environment_coordinates hθ).precomp
    (Sum.inl_injective : Function.Injective (Sum.inl : Site → Site ⊕ ℤ))
  exact h.comp (fun _ ↦ latticeBulkWeight N) (fun _ ↦ measurable_latticeBulkWeight _)

/-- The finite-`N` variance of the bulk noise, as in (2.11). -/
@[expose] noncomputable def bulkNoiseVariance (N : ℕ) : ℝ :=
  (2 * sqrt N) / (2 * sqrt N - 1)

theorem one_le_bulkNoiseVariance {N : ℕ} (hN : 1 < 2 * sqrt (N : ℝ)) :
    1 ≤ bulkNoiseVariance N := by
  unfold bulkNoiseVariance
  exact (le_div_iff₀ (sub_pos.mpr hN)).2 (by linarith)

theorem tendsto_bulkNoiseVariance : Tendsto bulkNoiseVariance atTop (𝓝 1) := by
  have hs : Tendsto (fun N : ℕ ↦ sqrt N) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun N : ℕ ↦ 1 / (2 * sqrt (N : ℝ))) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div_swap, zero_div] using
      (hs.const_div_atTop (1 : ℝ)).div_const 2
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hsmall) (by norm_num)
  rw [sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually_ge_atTop 1] with N hN
  change 1 / (1 - 1 / (2 * sqrt (N : ℝ))) = bulkNoiseVariance N
  unfold bulkNoiseVariance
  have hh : 0 < 2 * sqrt (N : ℝ) := by linarith
  have hden : 0 < 2 * sqrt (N : ℝ) - 1 := by linarith
  have hd : 1 - 1 / (2 * sqrt (N : ℝ)) = (2 * sqrt (N : ℝ) - 1) / (2 * sqrt N) := by
    field_simp [hh.ne']
  rw [hd, div_div_eq_mul_div, one_mul]

theorem bulkNoise_moments {N : ℕ} (hN : 6 ≤ 2 * sqrt (N : ℝ)) (p : Site) :
    let μ := environmentLaw (latticeTheta N)
    let X := bulkNoise N p
    Integrable (fun ω ↦ X ω ^ 4) μ ∧
      (∫ ω, X ω ∂μ) = 0 ∧
      (∫ ω, X ω ^ 2 ∂μ) = bulkNoiseVariance N ∧
      (∫ ω, X ω ^ 4 ∂μ) ≤ 48 ∧ Integrable X μ ∧ Integrable (fun ω ↦ X ω ^ 2) μ := by
  intro μ X
  have hθ : 0 < latticeTheta (N : ℝ) := by unfold latticeTheta; positivity
  have hN₀ : (0 : ℝ) < N := by
    by_contra! hn
    have hs := sqrt_eq_zero_of_nonpos hn
    linarith
  let : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw hθ
  let f (ω : Environment) := bulkWeight ω p
  let g := latticeBulkWeight (N : ℝ)
  have hf : Measurable f := measurable_environment_bulkWeight p
  have hg : Measurable g := measurable_latticeBulkWeight _
  have hmap : μ.map f = inverseGammaMeasure (2 * latticeTheta N) := map_environment_bulkWeight hθ p
  have h₄ : Integrable (fun w ↦ g w ^ 4) (μ.map f) := by
    rw [hmap]
    exact integrable_latticeBulkWeight_fourth (by linarith)
  have hi : Integrable (fun ω ↦ X ω ^ 4) μ :=
    (integrable_map_measure (hg.pow_const 4).aestronglyMeasurable hf.aemeasurable).mp h₄
  have hm : (∫ ω, X ω ∂μ) = 0 := by
    change (∫ ω, g (f ω) ∂μ) = 0
    rw [← integral_map hf.aemeasurable hg.aestronglyMeasurable, hmap]
    exact integral_latticeBulkWeight hN₀
  have hv : variance X μ = bulkNoiseVariance N := by
    have hmfp : MeasurePreserving f μ (inverseGammaMeasure (2 * latticeTheta N)) := ⟨hf, hmap⟩
    exact (hmfp.variance_fun_comp hg.aemeasurable).trans (variance_latticeBulkWeight (by linarith))
  have hi₂ : Integrable (fun ω ↦ X ω ^ 2) μ := by
    have hnorm : Integrable (fun ω ↦ ‖X ω‖ ^ (4 : ℕ)) μ := by
      simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] using hi
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_norm_pow_of_le (measurable_bulkNoise N p).aestronglyMeasurable
        (by decide : (2 : ℕ) ≤ 4) hnorm
  have hLp : MemLp X 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_bulkNoise N p).aestronglyMeasurable).2 hi₂
  have hm₂ : (∫ ω, X ω ^ 2 ∂μ) = bulkNoiseVariance N := by
    rw [variance_eq_sub hLp, hm, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hv
    simpa only [Pi.pow_apply] using hv
  refine ⟨hi, hm, hm₂, ?_, hLp.integrable (by norm_num), hi₂⟩
  change (∫ ω, g (f ω) ^ 4 ∂μ) ≤ 48
  rw [← integral_map hf.aemeasurable (hg.pow_const 4).aestronglyMeasurable, hmap]
  exact integral_latticeBulkWeight_fourth_le hN

theorem memLp_bulkNoise_two {N : ℕ} (hN : 6 ≤ 2 * sqrt (N : ℝ)) (p : Site) :
    MemLp (bulkNoise N p) 2 (environmentLaw (latticeTheta N)) :=
  (memLp_two_iff_integrable_sq (measurable_bulkNoise N p).aestronglyMeasurable).2
    (bulkNoise_moments hN p).2.2.2.2.2

end HalfSpaceKPZ.Polymer
