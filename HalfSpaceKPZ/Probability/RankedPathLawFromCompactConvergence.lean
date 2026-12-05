module

public import HalfSpaceKPZ.Probability.CompactInMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Weak ranked path convergence from common-space compact convergence -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ

/-- A measurable field of continuous ranked curves induces a probability law. -/
@[expose] def rankedPathLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℕ → C(ℝ,ℝ)) (mX : Measurable X) : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) :=
  ⟨μ.map X,(Measure.isProbabilityMeasure_map_iff mX.aemeasurable).2 inferInstance⟩

/-- Compact-uniform convergence in probability of each rank on the same
noise implies weak convergence of the whole continuous ranked law. -/
theorem tendsto_probabilityRankedPathLaw_of_compactUniformInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ → C(ℝ,ℝ)) (Y : Ω → ℕ → C(ℝ,ℝ))
    (mX : ∀ N, Measurable (X N)) (mY : Measurable Y)
    (hC : ∀ m R : ℕ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ μ {ω | ∃ x ∈ Icc (-(R:ℝ)) (R:ℝ),
        ε ≤ |X N ω m x-Y ω m x|}) atTop (𝓝 0)) :
    Tendsto (fun N ↦ rankedPathLaw μ (X N) (mX N)) atTop (𝓝 (rankedPathLaw μ Y mY)) := by
  let d (j : ℕ) := 1/((j:ℝ)+1)
  let B (j N m : ℕ) := {ω | ∃ x ∈ Icc (-(j:ℝ)) (j:ℝ), d j ≤ |X N ω m x-Y ω m x|}
  let U (j N : ℕ) := ⋃ m ∈ Finset.range (j+1), B j N m
  have hd (j : ℕ) : 0 < d j := by unfold d; positivity
  have hGood (j : ℕ) : ∀ᶠ N in atTop, μ (U j N) ≤ (1/2:ℝ≥0∞)^j := by
    have hSum : Tendsto (fun N ↦ ∑ m ∈ Finset.range (j+1), μ (B j N m)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (j+1))
        (fun m _ ↦ hC m j (d j) (hd j))
    have hε : (0:ℝ≥0∞) < (1/2:ℝ≥0∞)^j := ENNReal.pow_pos (by norm_num) _
    exact (hSum.eventually_le_const hε).mono fun N hN ↦
      (measure_biUnion_finset_le _ _).trans hN
  have hSmall : Tendsto d atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [d,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hN
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨s,_,hs⟩ := extraction_forall_of_eventually (P := fun j k ↦ μ (U j (ns k)) ≤ (1/2:ℝ≥0∞)^j)
    (fun j ↦ hns.eventually (hGood j))
  have hTail (j : ℕ) : μ (U j (ns (s j))) ≤ (1/2:ℝ≥0∞)^j := hs j
  have hSummable : (∑' j, μ (U j (ns (s j)))) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric]; norm_num) (tsum_le_tsum hTail)
  have hAE : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ X (ns (s j)) ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [ae_eventually_notMem hSummable] with ω hω
    apply tendsto_pi_nhds.mpr
    intro m
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℝ)
    obtain ⟨R₀,hR₀⟩ := exists_nat_gt R
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hω,eventually_ge_atTop (max m R₀),hSmall.eventually_lt_const hε] with j hj hj' hjε x hx
    have hm : m ∈ Finset.range (j+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left ..).trans hj'))
    have hx' : x ∈ Icc (-(j:ℝ)) (j:ℝ) := by
      have h := Metric.mem_closedBall.mp (hR hx)
      rw [Real.dist_eq,sub_zero] at h
      exact abs_le.mp (h.trans ((hR₀.le).trans (Nat.cast_le.mpr ((le_max_right ..).trans hj'))))
    have he : |X (ns (s j)) ω m x-Y ω m x| < d j :=
      lt_of_not_ge fun h ↦ hj (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,⟨x,hx',h⟩⟩⟩)
    simpa only [Real.dist_eq,abs_sub_comm] using he.trans hjε
  refine ⟨s,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_⟩
  have he (N : ℕ) : ∫ f, g f ∂(rankedPathLaw μ (X N) (mX N)).toMeasure =
      ∫ ω, g (X N ω) ∂μ := integral_map (mX N).aemeasurable g.continuous.aestronglyMeasurable
  have heY : ∫ f, g f ∂(rankedPathLaw μ Y mY).toMeasure =
      ∫ ω, g (Y ω) ∂μ := integral_map mY.aemeasurable g.continuous.aestronglyMeasurable
  simp_rw [he,heY]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
    (fun j ↦ (g.measurable.comp (mX (ns (s j)))).aestronglyMeasurable) (integrable_const _)
  · exact fun _ ↦ ae_of_all _ fun _ ↦ g.norm_coe_le_norm _
  · exact hAE.mono fun ω hω ↦ (g.continuous.tendsto (Y ω)).comp hω

end HalfSpaceKPZ
