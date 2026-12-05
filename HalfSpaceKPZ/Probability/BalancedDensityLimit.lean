module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Limits of balanced change-of-density identities -/

noncomputable section
public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- Bounded weights can be placed on both sides of a change-of-density
identity, passed to the limit, and then cancelled where they stay positive. -/
theorem map_eq_withDensity_map_of_balanced_limits {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {F G : Ω → Y} {Fₙ Gₙ : ℕ → Ω → Y}
    (hF : Measurable F) (hG : Measurable G)
    (hFₙ : ∀ n, Measurable (Fₙ n)) (hGₙ : ∀ n, Measurable (Gₙ n))
    (cF : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Fₙ n ω) atTop (𝓝 (F ω)))
    (cG : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Gₙ n ω) atTop (𝓝 (G ω)))
    {a r : Y → ℝ≥0∞} (ha : Measurable a) (hr : Measurable r)
    {p q : ℕ → Ω → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) (hq : ∀ n, Measurable (q n))
    (hpB : ∀ n ω, p n ω ≤ 1) (hqB : ∀ n ω, q n ω ≤ 1)
    (cp : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ p n ω) atTop (𝓝 (a (F ω))))
    (cq : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ q n ω) atTop (𝓝 (a (G ω)*r (G ω))))
    (hIdentity : ∀ (n : ℕ) (f : BoundedContinuousFunction Y ℝ≥0),
      (∫⁻ ω, p n ω*(f (Fₙ n ω) : ℝ≥0∞) ∂μ) = ∫⁻ ω, q n ω*(f (Gₙ n ω) : ℝ≥0∞) ∂μ)
    (haF₀ : ∀ᵐ y ∂μ.map F, a y ≠ 0) (haF₁ : ∀ᵐ y ∂μ.map F, a y ≠ ∞)
    (haG₀ : ∀ᵐ y ∂(μ.map G).withDensity r, a y ≠ 0)
    (haG₁ : ∀ᵐ y ∂(μ.map G).withDensity r, a y ≠ ∞) :
    μ.map F = (μ.map G).withDensity r := by
  have haB : ∀ᵐ y ∂μ.map F, a y ≤ 1 := by
    rw [ae_map_iff hF.aemeasurable (measurableSet_le ha measurable_const)]
    exact cp.mono fun ω hω ↦ le_of_tendsto hω (Eventually.of_forall fun n ↦ hpB n ω)
  have hFin : (∫⁻ y, a y ∂μ.map F) < ∞ := by
    calc
      _ ≤ ∫⁻ _ : Y, (1 : ℝ≥0∞) ∂μ.map F := lintegral_mono_ae haB
      _ = μ.map F Set.univ := lintegral_one
      _ < ∞ := measure_lt_top _ _
  let : IsFiniteMeasure ((μ.map F).withDensity a) := isFiniteMeasure_withDensity hFin.ne
  have hBal : (μ.map F).withDensity a = ((μ.map G).withDensity r).withDensity a := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f ↦ ?_
    let fE (y : Y) : ℝ≥0∞ := f y
    let B : ℝ≥0∞ := nnDist f 0
    have mf : Measurable fE := f.continuous.measurable.coe_nnreal_ennreal
    have cf : Continuous fE := ENNReal.continuous_coe.comp f.continuous
    have hB : ∀ y, fE y ≤ B := by
      intro y
      rw [ENNReal.coe_le_coe]
      exact BoundedContinuousFunction.NNReal.upper_bound f y
    have hBfin : (∫⁻ _ : Ω, B ∂μ) ≠ ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    have heq1 := tendsto_lintegral_of_dominated_convergence (μ := μ) (fun _ ↦ B)
      (fun n ↦ (hp n).mul (mf.comp (hFₙ n)))
      (fun n ↦ ae_of_all _ fun ω ↦ by
        change p n ω * fE (Fₙ n ω) ≤ B
        have h := mul_le_mul' (hpB n ω) (hB (Fₙ n ω))
        simpa only [one_mul] using h) hBfin
      (by
        filter_upwards [cp,cF] with ω hω hω'
        have hOne := le_of_tendsto hω (Eventually.of_forall fun n ↦ hpB n ω)
        exact ENNReal.Tendsto.mul hω (Or.inr ENNReal.coe_ne_top) ((cf.tendsto _).comp hω')
          (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top hOne)))
    have heq2 := tendsto_lintegral_of_dominated_convergence (μ := μ) (fun _ ↦ B)
      (fun n ↦ (hq n).mul (mf.comp (hGₙ n)))
      (fun n ↦ ae_of_all _ fun ω ↦ by
        change q n ω * fE (Gₙ n ω) ≤ B
        have h := mul_le_mul' (hqB n ω) (hB (Gₙ n ω))
        simpa only [one_mul] using h) hBfin
      (by
        filter_upwards [cq,cG] with ω hω hω'
        have hOne := le_of_tendsto hω (Eventually.of_forall fun n ↦ hqB n ω)
        exact ENNReal.Tendsto.mul hω (Or.inr ENNReal.coe_ne_top) ((cf.tendsto _).comp hω')
          (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top hOne)))
    change (∫⁻ y, fE y ∂(μ.map F).withDensity a) = ∫⁻ y, fE y ∂((μ.map G).withDensity r).withDensity a
    rw [lintegral_withDensity_eq_lintegral_mul _ ha mf,
      lintegral_withDensity_eq_lintegral_mul _ ha mf,
      lintegral_withDensity_eq_lintegral_mul _ hr (ha.mul mf),
      lintegral_map (ha.mul mf) hF,lintegral_map (hr.mul (ha.mul mf)) hG]
    have hLimit := tendsto_nhds_unique (heq1.congr fun n ↦ hIdentity n f) heq2
    refine hLimit.trans (lintegral_congr fun ω ↦ ?_)
    change (a (G ω) * r (G ω)) * fE (G ω) = r (G ω) * (a (G ω) * fE (G ω))
    ac_rfl
  have h := congrArg (fun ν : Measure Y ↦ ν.withDensity fun y ↦ (a y)⁻¹) hBal
  rwa [withDensity_inv_same₀ ha.aemeasurable haF₀ haF₁,
    withDensity_inv_same₀ ha.aemeasurable haG₀ haG₁] at h

end HalfSpaceKPZ
