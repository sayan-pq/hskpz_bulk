import SixVertexJams.BrownianLaw
import SixVertexJams.ContinuumProbe
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Two-sided Brownian motion from independent unit blocks

Each block is held at zero before its start and at its endpoint after
one unit of time. Thus the concatenation is a locally finite sum of
continuous paths.
-/

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

noncomputable section

/-- The measurable modification used for independent concatenation,
pinned to zero at time zero at every outcome. -/
def pinnedUnitSample (ω : NoiseSpace) : UnitPath :=
  let f := aemeasurable_brownianUnitSample.mk brownianUnitSample ω
  f - ContinuousMap.const UnitTime (f unitTimeZero)

theorem measurable_pinnedUnitSample : Measurable pinnedUnitSample := by
  let F := aemeasurable_brownianUnitSample.mk brownianUnitSample
  have hF : Measurable F := aemeasurable_brownianUnitSample.measurable_mk
  have hC : Continuous (fun f : UnitPath => f - ContinuousMap.const UnitTime (f unitTimeZero)) :=
    continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const (x := unitTimeZero)))
  exact hC.measurable.comp hF

theorem pinnedUnitSample_zero (ω : NoiseSpace) : pinnedUnitSample ω unitTimeZero = 0 := by
  simp [pinnedUnitSample]

theorem pinnedUnitSample_law : normalProduct.map pinnedUnitSample = brownianUnitMeasure := by
  unfold brownianUnitMeasure
  apply Measure.map_congr
  filter_upwards [aemeasurable_brownianUnitSample.ae_eq_mk] with ω h
  unfold pinnedUnitSample
  rw [← h]
  dsimp only
  rw [brownianUnitSample_zero]
  simp

abbrev TwoSidedNoise := (Bool × ℕ) → NoiseSpace

def twoSidedNoiseMeasure : Measure TwoSidedNoise :=
  Measure.infinitePi (fun _ : Bool × ℕ => normalProduct)

instance : IsProbabilityMeasure twoSidedNoiseMeasure := by unfold twoSidedNoiseMeasure; infer_instance

def sideSign (b : Bool) : ℝ := if b then 1 else -1

theorem sideSign_mul_le_abs (b : Bool) (t : ℝ) : sideSign b * t ≤ |t| := by
  cases b
  · simpa [sideSign] using neg_le_abs t
  · simpa [sideSign] using le_abs_self t

def blockTime (b : Bool) (k : ℕ) : C(ℝ, UnitTime) :=
  ⟨fun t => ⟨clipUnit (sideSign b * t - k), clipUnit_nonneg _, clipUnit_le_one _⟩,
    (continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub
      continuous_const))).subtype_mk _⟩

theorem blockTime_eq_zero {b : Bool} {k : ℕ} {t : ℝ} (h : sideSign b * t ≤ k) :
    blockTime b k t = unitTimeZero := by
  apply Subtype.ext
  exact clipUnit_of_nonpos (sub_nonpos.mpr h)

/-- The first finitely many blocks on each side of zero. -/
def twoSidedApprox (N : ℕ) (ω : TwoSidedNoise) : Probe.ContinuousPath :=
  ∑ k ∈ Finset.range N, ∑ b : Bool, (pinnedUnitSample (ω (b, k))).comp (blockTime b k)

theorem twoSidedApprox_apply (N : ℕ) (ω : TwoSidedNoise) (t : ℝ) :
    twoSidedApprox N ω t =
      ∑ k ∈ Finset.range N, ∑ b : Bool, pinnedUnitSample (ω (b, k)) (blockTime b k t) := by
  simp only [twoSidedApprox, ContinuousMap.sum_apply, ContinuousMap.comp_apply]

def twoSidedValue (ω : TwoSidedNoise) (t : ℝ) : ℝ :=
  ∑' k : ℕ, ∑ b : Bool, pinnedUnitSample (ω (b, k)) (blockTime b k t)

theorem twoSidedValue_eq_approx (ω : TwoSidedNoise) {t : ℝ} {N : ℕ}
    (h : |t| ≤ (N : ℝ)) : twoSidedValue ω t = twoSidedApprox N ω t := by
  rw [twoSidedValue, twoSidedApprox_apply]
  apply tsum_eq_sum
  intro k hk
  have hk' : N ≤ k := Nat.le_of_not_gt fun hlt => hk (Finset.mem_range.mpr hlt)
  apply Finset.sum_eq_zero
  intro b _
  rw [blockTime_eq_zero ((sideSign_mul_le_abs b t).trans (h.trans (by exact_mod_cast hk'))),
    pinnedUnitSample_zero]

theorem continuous_twoSidedValue (ω : TwoSidedNoise) : Continuous (twoSidedValue ω) := by
  apply continuous_iff_continuousAt.2
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt |t|
  have he : ∀ᶠ u in 𝓝 t, |u| < (N : ℝ) :=
    (isOpen_lt continuous_abs continuous_const).eventually_mem hN
  exact (twoSidedApprox N ω).continuous.continuousAt.congr
    (he.mono fun _u hu => (twoSidedValue_eq_approx ω hu.le).symm)

/-- Two independent Brownian concatenations, coupled only at the
deterministic common value zero. -/
def twoSidedSample (ω : TwoSidedNoise) : Probe.ContinuousPath :=
  ⟨twoSidedValue ω, continuous_twoSidedValue ω⟩

theorem twoSidedSample_apply_eq_approx (ω : TwoSidedNoise) {t : ℝ} {N : ℕ}
    (h : |t| ≤ (N : ℝ)) : twoSidedSample ω t = twoSidedApprox N ω t :=
  twoSidedValue_eq_approx ω h

theorem twoSidedSample_zero (ω : TwoSidedNoise) : twoSidedSample ω 0 = 0 := by
  rw [twoSidedSample_apply_eq_approx ω (N := 0) (by simp), twoSidedApprox_apply]
  simp

theorem measurable_twoSidedApprox (N : ℕ) : Measurable (twoSidedApprox N) := by
  apply Finset.measurable_fun_sum
  intro k _
  apply Finset.measurable_fun_sum
  intro b _
  exact (ContinuousMap.continuous_precomp (blockTime b k)).measurable.comp
    (measurable_pinnedUnitSample.comp (measurable_pi_apply _))

theorem tendsto_twoSidedApprox (ω : TwoSidedNoise) :
    Tendsto (fun N => twoSidedApprox N ω) atTop (𝓝 (twoSidedSample ω)) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_abs.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with M hM t ht
  have habs : |t| ≤ (M : ℝ) :=
    (hR (mem_image_of_mem abs ht)).trans (hN.le.trans (by exact_mod_cast hM))
  rw [← twoSidedSample_apply_eq_approx ω habs]
  exact hKU ht

theorem measurable_twoSidedSample : Measurable twoSidedSample :=
  measurable_of_tendsto_metrizable measurable_twoSidedApprox (tendsto_pi_nhds.2 tendsto_twoSidedApprox)

/-- The constructed two-sided Wiener law on continuous real paths. -/
def twoSidedBrownianMeasure : Measure Probe.ContinuousPath :=
  twoSidedNoiseMeasure.map twoSidedSample

instance : IsProbabilityMeasure twoSidedBrownianMeasure :=
  Measure.isProbabilityMeasure_map measurable_twoSidedSample.aemeasurable

theorem twoSidedBrownianMeasure_zero_ae :
    ∀ᵐ f ∂twoSidedBrownianMeasure, f 0 = 0 := by
  unfold twoSidedBrownianMeasure
  exact (ae_map_iff measurable_twoSidedSample.aemeasurable
    (isClosed_eq (continuous_eval_const (x := (0 : ℝ))) continuous_const).measurableSet).2
      (Eventually.of_forall twoSidedSample_zero)

end

end SixVertexJams.Brownian
