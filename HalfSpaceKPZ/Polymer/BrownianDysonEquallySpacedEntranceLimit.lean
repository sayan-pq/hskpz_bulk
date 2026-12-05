module

public import HalfSpaceKPZ.Polymer.BrownianDysonEquallySpacedEntranceBound
public import HalfSpaceKPZ.Polymer.PoissonDysonWeakLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak convergence to the normalized Brownian entrance at arbitrary rank -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

variable {n : ℕ}

/-- The zero-row entrance density is Borel. -/
theorem measurable_brownianDysonOrderedEntranceDensity (T : ℝ≥0) :
    Measurable (brownianDysonOrderedEntranceDensity (n := n) T) := by
  have hSet : MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
    have he : {y : Fin n → ℝ | StrictMono y} = ⋂ i : Fin n, ⋂ j : Fin n,
        {y | i < j → y i < y j} := by
      ext y
      simp only [mem_ofPred_eq,mem_iInter,StrictMono]
    rw [he]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i < j
    · simpa only [hij,true_implies] using (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
    · simp [hij]
  unfold brownianDysonOrderedEntranceDensity
  apply Measurable.ite hSet _ measurable_const
  simp_rw [brownianDysonEntranceDensity,Matrix.det_vandermonde]
  apply Measurable.ennreal_ofReal
  apply Measurable.div_const
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun i _ ↦ (continuous_heatKernel T).measurable.comp (measurable_pi_apply i)
  · apply Measurable.pow_const
    exact Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
      (measurable_pi_apply j).sub (measurable_pi_apply i)

private theorem measurable_brownianDysonDensity_equallySpaced (T : ℝ≥0) (ε : ℝ) :
    Measurable (brownianDysonDensity T (brownianDysonEquallySpacedStart (n := n) ε)) :=
  (measurable_brownianDysonDensity T).comp (measurable_const.prodMk measurable_id)

/-- The zero-row density has mass one by domination of the strict-start law. -/
theorem lintegral_brownianDysonOrderedEntranceDensity {T : ℝ≥0} (hT : 0 < T) :
    (∫⁻ y : Fin n → ℝ, brownianDysonOrderedEntranceDensity T y) = 1 := by
  have hnonneg : 0 ≤ᵐ[volume] brownianDysonEquallySpacedEntranceEnvelope (n := n) T :=
    ae_of_all _ (brownianDysonEquallySpacedEntranceEnvelope_nonneg T)
  have hfin : (∫⁻ y, ENNReal.ofReal (brownianDysonEquallySpacedEntranceEnvelope T y)) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal hnonneg).mp
      (integrable_brownianDysonEquallySpacedEntranceEnvelope hT n).hasFiniteIntegral).ne
  have hεB : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT (by norm_num)
  have hεP : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h := tendsto_lintegral_filter_of_dominated_convergence
    (μ := (volume : Measure (Fin n → ℝ))) (f := brownianDysonOrderedEntranceDensity T)
    (F := fun ε : ℝ ↦ brownianDysonDensity T (brownianDysonEquallySpacedStart ε))
    (fun y ↦ ENNReal.ofReal (brownianDysonEquallySpacedEntranceEnvelope T y))
    (Eventually.of_forall (measurable_brownianDysonDensity_equallySpaced T))
    (hεB.mono fun _ hε ↦ ae_of_all _ fun y ↦
      brownianDysonDensity_equallySpaced_le_envelope hT hε.1 hε.2 y)
    hfin (ae_of_all _ (tendsto_brownianDysonDensity_equallySpaced T))
  exact (tendsto_nhds_unique (h.congr' (hεP.mono fun _ hε ↦
    lintegral_brownianDysonDensity hT (strictMono_brownianDysonEquallySpacedStart hε))) tendsto_const_nhds)

/-- Normalized increasing entrance law from the collapsed row. -/
@[expose] def brownianDysonOrderedEntranceLaw {T : ℝ≥0} (hT : 0 < T) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨volume.withDensity (brownianDysonOrderedEntranceDensity T),⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_brownianDysonOrderedEntranceDensity (n := n) hT]⟩⟩

theorem brownianDysonOrderedEntranceDensity_ne_top (T : ℝ≥0) (y : Fin n → ℝ) :
    brownianDysonOrderedEntranceDensity T y ≠ ∞ := by
  unfold brownianDysonOrderedEntranceDensity
  split_ifs <;> simp

/-- The entrance law is supported on strictly ordered particle rows. -/
theorem ae_strictMono_brownianDysonOrderedEntranceLaw {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ y ∂(brownianDysonOrderedEntranceLaw (n := n) hT : Measure (Fin n → ℝ)), StrictMono y := by
  have hM : MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
    have he : {y : Fin n → ℝ | StrictMono y} = ⋂ i : Fin n, ⋂ j : Fin n, {y | i < j → y i < y j} := by
      ext y
      simp only [mem_ofPred_eq,mem_iInter,StrictMono]
    rw [he]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i < j
    · simpa only [hij,true_implies] using (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
    · simp [hij]
  change ∀ᵐ y ∂volume.withDensity (brownianDysonOrderedEntranceDensity T), StrictMono y
  rw [ae_iff]
  change (volume.withDensity (brownianDysonOrderedEntranceDensity T)) {y : Fin n → ℝ | StrictMono y}ᶜ = 0
  rw [withDensity_apply _ hM.compl]
  rw [setLIntegral_congr_fun hM.compl (show Set.EqOn (brownianDysonOrderedEntranceDensity T)
      (fun _ ↦ 0) {y : Fin n → ℝ | StrictMono y}ᶜ from ?_),lintegral_zero]
  exact fun y hy ↦ ite_eq_right (show ¬ StrictMono y from hy)

end HalfSpaceKPZ.Polymer
