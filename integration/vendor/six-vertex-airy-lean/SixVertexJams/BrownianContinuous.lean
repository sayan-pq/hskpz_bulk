import SixVertexJams.BrownianInterpolation
import SixVertexJams.BrownianNoiseBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Almost-sure continuous Brownian paths

The midpoint-noise bound gives a summable sequence of uniform path
increments. We take the limit in the complete space of continuous paths.
-/

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

instance unitPathMeasurableSpace : MeasurableSpace UnitPath := borel UnitPath
instance unitPathBorelSpace : BorelSpace UnitPath := ⟨rfl⟩

theorem measurable_brownianApprox (n : ℕ) : Measurable (brownianApprox n) := by
  let F := fun (x : Fin (2 ^ n) → ℝ) => ∑ j, x j • interpolationWeightContinuous n j
  have hC : Continuous F := continuous_finsetSum _ fun j _ =>
    (continuous_apply j).smul continuous_const
  exact hC.measurable.comp (Measurable.of_eval (measurable_dyadicIncrement n))

theorem splitAmplitude_pow (n : ℕ) :
    splitAmplitude n = (Real.sqrt (1 / 2 : ℝ)) ^ n := by
  unfold splitAmplitude dyadicVariance
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ, Real.sqrt_mul (by positivity), hn, pow_succ]

theorem summable_level_increments :
    Summable (fun n : ℕ => splitAmplitude n / 2 * levelNoiseBound n) := by
  let r := Real.sqrt (1 / 2 : ℝ) * (4 / 3)
  have hq : Real.sqrt (1 / 2 : ℝ) < 3 / 4 := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have h := (summable_geometric_of_lt_one hr₀ hr₁).div_const 2
  convert h using 1
  funext n
  simp only [splitAmplitude_pow, levelNoiseBound, r, mul_pow]
  ring

theorem cauchySeq_brownianApprox_of_eventually {ω : NoiseSpace}
    (hω : ∀ᶠ n in atTop, ∀ j : Fin (2 ^ n), |ω (freshIndex n j)| ≤ levelNoiseBound n) :
    CauchySeq (fun n => brownianApprox n ω) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  apply cauchySeq_of_summable_dist
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n => dist_nonneg) (fun n => ?_)
    ((summable_nat_add_iff N).2 summable_level_increments)
  rw [dist_comm, dist_eq_norm]
  exact norm_brownianApprox_succ_sub_le _ _ (by unfold levelNoiseBound; positivity)
    (hN _ (Nat.le_add_left _ _))

theorem ae_cauchySeq_brownianApprox :
    ∀ᵐ ω ∂normalProduct, CauchySeq (fun n => brownianApprox n ω) := by
  filter_upwards [ae_eventually_levelNoiseBound] with ω hω
  exact cauchySeq_brownianApprox_of_eventually hω

open Classical in
/-- The continuous path selected by the uniform Gaussian interpolation limit. -/
def brownianUnitSample (ω : NoiseSpace) : UnitPath :=
  if h : CauchySeq (fun n => brownianApprox n ω) then
    (cauchySeq_tendsto_of_complete h).choose
  else 0

theorem ae_tendsto_brownianUnitSample :
    ∀ᵐ ω ∂normalProduct, Tendsto (fun n => brownianApprox n ω) atTop (𝓝 (brownianUnitSample ω)) := by
  filter_upwards [ae_cauchySeq_brownianApprox] with ω hω
  rw [brownianUnitSample, dif_pos hω]
  exact (cauchySeq_tendsto_of_complete hω).choose_spec

theorem aemeasurable_brownianUnitSample : AEMeasurable brownianUnitSample normalProduct :=
  aemeasurable_of_tendsto_metrizable_ae'
    (fun n => (measurable_brownianApprox n).aemeasurable) ae_tendsto_brownianUnitSample

/-- The law of the constructed continuous process on the unit interval. -/
def brownianUnitMeasure : Measure UnitPath := normalProduct.map brownianUnitSample

instance : IsProbabilityMeasure brownianUnitMeasure :=
  (Measure.isProbabilityMeasure_map_iff aemeasurable_brownianUnitSample).2 inferInstance

def unitTimeZero : UnitTime := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

theorem brownianUnitSample_zero (ω : NoiseSpace) : brownianUnitSample ω unitTimeZero = 0 := by
  by_cases h : CauchySeq (fun n => brownianApprox n ω)
  · rw [brownianUnitSample, dif_pos h]
    have hlim := ((continuous_eval_const (x := unitTimeZero)).tendsto _).comp
      (cauchySeq_tendsto_of_complete h).choose_spec
    have hz (n : ℕ) : brownianApprox n ω unitTimeZero = 0 := by
      rw [brownianApprox_apply, incrementCombination]
      apply Finset.sum_eq_zero
      intro j _
      have h0 : interpolationWeight n j unitTimeZero = 0 := by
        unfold interpolationWeight
        apply clipUnit_of_nonpos
        change (2 : ℝ) ^ n * 0 - (j : ℕ) ≤ 0
        simp
      simp [h0]
    have heq : ((fun f : UnitPath => f unitTimeZero) ∘ fun n => brownianApprox n ω) = fun _ => 0 :=
      funext hz
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds (x := (0 : ℝ)))
  · simp [brownianUnitSample, h]

end

end SixVertexJams.Brownian
