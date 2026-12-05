module

public import HalfSpaceKPZ.Probability.BoundedDensityLimit
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! # Weak limits with varying bounded density weights -/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

namespace HalfSpaceKPZ

variable {S : Type*} [TopologicalSpace S] [SecondCountableTopology S] [IsCompletelyMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S]

/-- Weakly convergent probability measures integrate uniformly bounded
continuous tests that converge uniformly on each compact set. -/
theorem tendsto_integral_of_bounded_compactUniform {μ : ProbabilityMeasure S} {μs : ℕ → ProbabilityMeasure S}
    (hμ : Tendsto μs atTop (𝓝 μ)) (F : ℕ → S →ᵇ ℝ) (f : S →ᵇ ℝ)
    {M : ℝ} (hM : 0 < M) (hBound : ∀ n x, ‖F n x-f x‖ ≤ M)
    (hF : ∀ K : Set S, IsCompact K → TendstoUniformlyOn (fun n ↦ ⇑(F n)) f atTop K) :
    Tendsto (fun n ↦ ∫ x, F n x ∂(μs n : Measure S)) atTop (𝓝 (∫ x, f x ∂(μ : Measure S))) := by
  let := upgradeIsCompletelyMetrizable S
  have hC := hμ.isCompact_insert_range
  have hSub : closure (range μs) ⊆ insert μ (range μs) := closure_minimal (subset_insert _ _) hC.isClosed
  have hT := isTightMeasureSet_of_isCompact_closure (hC.of_isClosed_subset isClosed_closure hSub)
  have hZero : Tendsto (fun n ↦ (∫ x, F n x ∂(μs n : Measure S))-(∫ x, f x ∂(μs n : Measure S))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ := ε/(4*M)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hF K hK) (ε/4) (by positivity)] with n hn
    let ρ := (μs n : Measure S)
    let D (x : S) := F n x-f x
    have hD : Integrable D ρ := ((F n).integrable _).sub (f.integrable _)
    have hMeas : MeasurableSet K := hK.isClosed.measurableSet
    have hMass : (ρ.restrict K).real univ ≤ 1 := by
      rw [Measure.real_def,Measure.restrict_apply_univ]
      have h : ρ K ≤ 1 := (measure_mono (subset_univ K)).trans_eq (measure_univ (μ := ρ))
      exact (ENNReal.toReal_le_toReal (measure_ne_top ρ K) ENNReal.one_ne_top).mpr h
    have hMassC : (ρ.restrict Kᶜ).real univ ≤ δ := by
      have h := hTail ρ ⟨μs n,mem_range_self n,rfl⟩
      rw [Measure.real_def,Measure.restrict_apply_univ,← ENNReal.toReal_ofReal hδ.le]
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h
    have hOn : ‖∫ x in K, D x ∂ρ‖ ≤ ε/4 := by
      have hAe : ∀ᵐ x ∂ρ.restrict K, ‖D x‖ ≤ ε/4 := by
        filter_upwards [ae_restrict_mem hMeas] with x hx
        have h := (hn x hx).le
        rw [dist_comm,dist_eq_norm] at h
        exact h
      exact (norm_integral_le_of_norm_le_const hAe).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMass (by positivity : 0 ≤ ε/4))
    have hOff : ‖∫ x in Kᶜ, D x ∂ρ‖ ≤ M*δ :=
      (norm_integral_le_of_norm_le_const (Eventually.of_forall (hBound n))).trans
        (mul_le_mul_of_nonneg_left hMassC hM.le)
    rw [dist_zero_right,← integral_sub ((F n).integrable _) (f.integrable _)]
    change ‖∫ x, D x ∂ρ‖ < ε
    rw [← integral_add_compl hMeas hD]
    refine (norm_add_le _ _).trans_lt ((add_le_add hOn hOff).trans_lt ?_)
    dsimp only [δ]
    have he : M*(ε/(4*M)) = ε/4 := by field_simp [hM.ne']
    rw [he]
    linarith
  have h := hZero.add ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) f)
  simpa only [sub_add_cancel,zero_add] using h

/-- The normalized positive soft tilts converge when the weights have a
common bound and converge uniformly on each compact set. -/
theorem tendsto_probabilityTilt_of_compactUniform {μ : ProbabilityMeasure S} {μs : ℕ → ProbabilityMeasure S}
    (hμ : Tendsto μs atTop (𝓝 μ)) (w : ℕ → S →ᵇ ℝ) (W : S →ᵇ ℝ)
    (hw : ∀ n x, 0 < w n x) (hW : ∀ x, 0 < W x)
    {M : ℝ} (hM : 0 < M) (hBound : ∀ n x, ‖w n x-W x‖ ≤ M)
    (h : ∀ K : Set S, IsCompact K → TendstoUniformlyOn (fun n ↦ ⇑(w n)) W atTop K) :
    Tendsto (fun n ↦ probabilityTilt (μs n) (w n) (hw n)) atTop (𝓝 (probabilityTilt μ W hW)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp_rw [integral_probabilityTilt]
  apply Tendsto.div _ (tendsto_integral_of_bounded_compactUniform hμ w W hM hBound h)
    (integral_boundedWeight_pos μ W hW).ne'
  apply tendsto_integral_of_bounded_compactUniform hμ (fun n ↦ w n*g) (W*g) (M := M*(‖g‖+1)) (by positivity)
  · intro n x
    change ‖w n x*g x-W x*g x‖ ≤ _
    rw [← sub_mul,norm_mul]
    exact mul_le_mul (hBound n x) ((g.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) hM.le
  · intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K hK) (ε/(‖g‖+1)) (by positivity)] with n hn x hx
    change dist (W x*g x) (w n x*g x) < ε
    rw [dist_eq_norm,← sub_mul,norm_mul]
    have hNorm : ‖W x-w n x‖ < ε/(‖g‖+1) := by simpa only [dist_eq_norm] using hn x hx
    calc
      _ ≤ ‖W x-w n x‖*(‖g‖+1) := mul_le_mul_of_nonneg_left ((g.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
      _ < ε := (mul_lt_mul_of_pos_right hNorm (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))

end HalfSpaceKPZ
