module

public import HalfSpaceKPZ.Polymer.SpatialWindowApproximation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # Removal of spatial cutoffs from annealed Gaussian bounds -/

public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem integrable_gaussian_with_drift (c y drift : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ exp (drift*x-c*(x-y)^2)) := by
  let a := y + drift / (2*c)
  let d := drift*y + drift^2 / (4*c)
  have he (x : ℝ) : drift*x-c*(x-y)^2 = d + (-c*(x-a)^2) := by
    dsimp [d,a]
    field_simp
    ring
  simp_rw [he, exp_add]
  exact ((integrable_exp_neg_mul_sq hc).comp_sub_right a).const_mul _

theorem tendsto_gaussian_with_drift_tail (D c y drift : ℝ) (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ ∫ x in Ioi (m : ℝ), D * exp (drift*x-c*(x-y)^2)) atTop (𝓝 0) := by
  let F (x : ℝ) := D * exp (drift*x-c*(x-y)^2)
  have hF : Integrable F := (integrable_gaussian_with_drift c y drift hc).const_mul _
  simp_rw [← integral_indicator measurableSet_Ioi]
  have hzero : (∫ _x : ℝ, (0 : ℝ)) = 0 := by simp
  rw [← hzero]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖)
    (fun m ↦ (hF.indicator measurableSet_Ioi).aestronglyMeasurable) hF.norm ?_ ?_
  · exact fun m ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _
  · refine Eventually.of_forall fun x ↦ Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x] with m hm
    simp [not_lt_of_ge hm]

/-- An integrable bound for the expected pointwise norm gives integrability
on the product space and bounds the expected norm of the spatial integral. -/
theorem spatial_integral_mean_norm_le {X Ω E : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure X) [SigmaFinite ρ]
    (μ : Measure Ω) [SigmaFinite μ] {F : X → Ω → E} (hF : Measurable (Function.uncurry F))
    (hi : ∀ᵐ x ∂ρ, Integrable (F x) μ) {G : X → ℝ} (hG : Integrable G ρ)
    (hbound : ∀ᵐ x ∂ρ, (∫ ω, ‖F x ω‖ ∂μ) ≤ G x) :
    Integrable (Function.uncurry F) (ρ.prod μ) ∧
    (∫ ω, ‖∫ x, F x ω ∂ρ‖ ∂μ) ≤ ∫ x, G x ∂ρ := by
  have hmean : Integrable (fun x ↦ ∫ ω, ‖F x ω‖ ∂μ) ρ := by
    refine hG.mono' hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hbound] with x hx
    rwa [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  have hprod : Integrable (Function.uncurry F) (ρ.prod μ) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨hi,hmean⟩
  refine ⟨hprod,?_⟩
  calc
    _ ≤ ∫ ω, ∫ x, ‖F x ω‖ ∂ρ ∂μ :=
      integral_mono hprod.integral_prod_right.norm hprod.norm.integral_prod_right
        fun ω ↦ norm_integral_le_integral_norm _
    _ = ∫ x, ∫ ω, ‖F x ω‖ ∂μ ∂ρ := (integral_integral_swap hprod.norm).symm
    _ ≤ ∫ x, G x ∂ρ := integral_mono_ae hmean hG hbound

/-- A uniform Gaussian first-moment envelope controls the mean absolute error
from discarding the tail even under deterministic exponential reweighting. -/
theorem exists_weighted_tail_bound_of_gaussian_mean (D c y drift : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : ℝ → Ω → ℝ), Measurable (Function.uncurry F) →
      (∀ x > R, Integrable (F x) μ) →
      (∀ x > R, ∀ᵐ ω ∂μ, 0 ≤ F x ω) →
      (∀ x > R, (∫ ω, F x ω ∂μ) ≤ D * exp (-c*(x-y)^2)) →
      ∀ L : ℝ, R ≤ L →
      Integrable (fun ω ↦ ∫ x in Ioi L, exp (drift*x) * F x ω) μ ∧
      (∫ ω, ‖∫ x in Ioi L, exp (drift*x) * F x ω‖ ∂μ) ≤ ε := by
  obtain ⟨m,hm⟩ := ((tendsto_gaussian_with_drift_tail D c y drift hc).eventually_lt_const hε).exists
  refine ⟨m,Nat.cast_nonneg _,?_⟩
  intro Ω _ μ _ F hF hi hp hb L hL
  let ρ := (volume : Measure ℝ).restrict (Ioi L)
  let G (x : ℝ) (ω : Ω) := exp (drift*x) * F x ω
  let H (x : ℝ) := D * exp (drift*x-c*(x-y)^2)
  have hG : Measurable (Function.uncurry G) := by
    change Measurable (fun z : ℝ × Ω ↦ exp (drift*z.1) * (Function.uncurry F) z)
    exact (measurable_fst.const_mul drift).exp.mul hF
  have hGi : ∀ᵐ x ∂ρ, Integrable (G x) μ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    exact (hi x (hL.trans_lt hx)).const_mul _
  have hpoint : ∀ᵐ x ∂ρ, (∫ ω, ‖G x ω‖ ∂μ) ≤ H x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    have hnorm : (fun ω ↦ ‖G x ω‖) =ᵐ[μ] G x :=
      (hp x (hL.trans_lt hx)).mono fun ω hω ↦ Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) hω)
    rw [integral_congr_ae hnorm, show (∫ ω, G x ω ∂μ) =
      exp (drift*x) * ∫ ω, F x ω ∂μ from integral_const_mul _ _]
    exact (mul_le_mul_of_nonneg_left (hb x (hL.trans_lt hx)) (exp_nonneg _)).trans_eq (by
      dsimp [H]
      rw [mul_left_comm, ← exp_add]
      rw [neg_mul, ← sub_eq_add_neg])
  have hHi : Integrable H := (integrable_gaussian_with_drift c y drift hc).const_mul _
  obtain ⟨hprod,hmean⟩ := spatial_integral_mean_norm_le ρ μ hG hGi hHi.integrableOn hpoint
  refine ⟨hprod.integral_prod_right,?_⟩
  calc
    _ ≤ ∫ x in Ioi L, H x := hmean
    _ ≤ ∫ x in Ioi (m : ℝ), H x :=
      setIntegral_mono_set hHi.integrableOn (Eventually.of_forall fun x ↦ mul_nonneg hD (exp_nonneg _))
        (Eventually.of_forall (fun x (hx : x ∈ Ioi L) ↦ Ioi_subset_Ioi hL hx))
    _ ≤ ε := hm.le

end HalfSpaceKPZ.Polymer
