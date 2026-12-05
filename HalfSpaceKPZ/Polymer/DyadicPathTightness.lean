module

public import HalfSpaceKPZ.Polymer.DyadicPathBounds
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

/-! # Tightness from summable dyadic increment tails -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

abbrev UnitIntervalRealPath := C(Icc (0:ℝ) 1,ℝ)

/-- The adjacent increment on the dyadic grid of a unit-interval path. -/
@[expose] noncomputable def dyadicPathIncrement (n : ℕ) (k : Fin (2^n)) (f : UnitIntervalRealPath) : ℝ :=
  f ⟨dyadicPathPoint n (k.val+1),dyadicPathPoint_mem_unitInterval k.isLt⟩ -
    f ⟨dyadicPathPoint n k.val,dyadicPathPoint_mem_unitInterval k.isLt.le⟩

private theorem path_norm_le_of_dyadic (f : UnitIntervalRealPath) (hf₀ : f ⟨0,by simp⟩ = 0)
    {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ n k, ‖dyadicPathIncrement n k f‖ ≤ M*q^n) : ‖f‖ ≤ M/(1-q) := by
  let g (x : ℝ) := f (projIcc 0 1 (by norm_num) x)
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : g x = f ⟨x,hx⟩ :=
    congrArg f (projIcc_of_mem (by norm_num : (0:ℝ) ≤ 1) hx)
  have h₀ : g 0 = 0 := (he 0 (by simp)).trans hf₀
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ M/(1-q))).mpr
  intro x
  have hx := norm_path_sub_origin_le_of_dyadic g hg.continuousOn hM hq hq₁
    (fun n k hk ↦ by
      rw [he _ (dyadicPathPoint_mem_unitInterval hk),he _ (dyadicPathPoint_mem_unitInterval hk.le)]
      exact h n ⟨k,hk⟩) x x.property
  rw [h₀,sub_zero,he _ x.property] at hx
  exact hx

/-- If the path starts at zero, the event of a large path supremum is
bounded by the sum of the events of a large dyadic increment. -/
theorem measure_norm_path_gt_le_dyadic (μ : Measure UnitIntervalRealPath)
    (h₀ : ∀ᵐ f ∂μ, f ⟨0,by simp⟩ = 0)
    {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q) (hq₁ : q < 1) :
    μ {f | M/(1-q) < ‖f‖} ≤
      ∑' n : ℕ, ∑' k : Fin (2^n), μ {f | M*q^n < ‖dyadicPathIncrement n k f‖} := by
  let A (n : ℕ) (k : Fin (2^n)) := {f : UnitIntervalRealPath | M*q^n < ‖dyadicPathIncrement n k f‖}
  have hs : μ {f | M/(1-q) < ‖f‖} ≤ μ (⋃ n : ℕ, ⋃ k : Fin (2^n), A n k) := by
    apply measure_mono_ae
    filter_upwards [h₀] with f hf hF
    contrapose! hF
    apply path_norm_le_of_dyadic f hf hM hq hq₁
    intro n k
    exact le_of_not_gt fun h ↦ hF (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨k,h⟩⟩)
  exact hs.trans ((measure_iUnion_le _).trans (tsum_le_tsum fun _ ↦ measure_iUnion_le _))

/-- Uniformly summable increment-tail estimates imply tightness of the
supremum laws of continuous paths that start at zero. -/
theorem isTightMeasureSet_pathNorm_of_dyadic {ι : Type*} (μ : ι → Measure UnitIntervalRealPath)
    (h₀ : ∀ i, ∀ᵐ f ∂μ i, f ⟨0,by simp⟩ = 0) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (B : ℝ → ℕ → ℝ≥0∞) (hB : Tendsto (fun M ↦ ∑' n : ℕ, (2:ℝ≥0∞)^n * B M n) atTop (𝓝 0))
    (h : ∀ i (M : ℝ), 0 ≤ M → ∀ n k,
      μ i {f | M*q^n < ‖dyadicPathIncrement n k f‖} ≤ B M n) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (fun f ↦ ‖f‖)) := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have hQ : Tendsto (fun r : ℝ ↦ r*(1-q)) atTop atTop := tendsto_id.atTop_mul_const (sub_pos.mpr hq₁)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB.comp hQ)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  refine iSup₂_le ?_
  intro ν hν
  obtain ⟨i,rfl⟩ := hν
  rw [Measure.map_apply continuous_norm.measurable (measurableSet_lt measurable_const continuous_norm.measurable)]
  have he : (fun f : UnitIntervalRealPath ↦ ‖f‖) ⁻¹' {x : ℝ | r < ‖x‖} = {f | r*(1-q)/(1-q) < ‖f‖} := by
    ext f
    simp only [mem_preimage,mem_ofPred_eq,Real.norm_of_nonneg (norm_nonneg f),mul_div_cancel_right₀ _ (sub_pos.mpr hq₁).ne']
  rw [he]
  refine (measure_norm_path_gt_le_dyadic (μ i) (h₀ i) (mul_nonneg hr (sub_pos.mpr hq₁).le) hq hq₁).trans ?_
  apply tsum_le_tsum
  intro n
  calc
    _ ≤ ∑' _k : Fin (2^n), B (r*(1-q)) n := tsum_le_tsum fun k ↦
      h i _ (mul_nonneg hr (sub_pos.mpr hq₁).le) n k
    _ = _ := by simp [tsum_fintype,nsmul_eq_mul]

end HalfSpaceKPZ.Polymer
