module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Compact-uniform comparison from tight path marginals and coupled evaluations -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- Under tight marginals on continuous paths over a compact parameter space,
coupled agreement in probability at every parameter gives agreement in
probability in the uniform norm. -/
theorem tendstoInMeasure_sub_of_evaluation_and_tightness
    {K Ω : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace Ω]
    [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)]
    {μ : Measure Ω} (X Y : ℕ → Ω → C(K,ℝ))
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXT : IsTightMeasureSet (range fun n ↦ μ.map (X n)))
    (hYT : IsTightMeasureSet (range fun n ↦ μ.map (Y n)))
    (hPoint : ∀ (x : K) (a : ℝ), 0 < a →
      Tendsto (fun n ↦ μ {w | a ≤ |X n w x-Y n w x|}) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n w ↦ X n w-Y n w) atTop (fun _ ↦ 0) := by
  classical
  rw [tendstoInMeasure_iff_norm]
  simp only [sub_zero]
  intro a ha
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hε₀ : 0 < ε/3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨A,hA,hAT⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hXT
    (ε/3) hε₀
  obtain ⟨B,hB,hBT⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hYT
    (ε/3) hε₀
  let D := {p : C(K,ℝ) × C(K,ℝ) | a ≤ ‖p.1-p.2‖}
  let U (x : K) := {p : C(K,ℝ) × C(K,ℝ) | a/2 < |p.1 x-p.2 x|}
  have hD : IsClosed D := isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm
  have hU (x : K) : IsOpen (U x) := isOpen_lt continuous_const
    ((((continuous_eval_const x).comp continuous_fst).sub
      ((continuous_eval_const x).comp continuous_snd)).abs)
  have hCover : A ×ˢ B ∩ D ⊆ ⋃ x, U x := by
    intro p hp
    by_contra hn
    have hh (x : K) : ‖(p.1-p.2) x‖ ≤ a/2 := by
      change |p.1 x-p.2 x| ≤ _
      exact le_of_not_gt fun h ↦ hn (mem_iUnion.mpr ⟨x,h⟩)
    have h := (ContinuousMap.norm_le _ (by positivity : 0 ≤ a/2)).mpr hh
    have ha' : a ≤ ‖p.1-p.2‖ := hp.2
    linarith
  obtain ⟨S,hS⟩ := ((hA.prod hB).inter_right hD).elim_finite_subcover U hU hCover
  let E (n : ℕ) (x : K) := {w | a/2 ≤ |X n w x-Y n w x|}
  have hE (x : K) : Tendsto (fun n ↦ μ (E n x)) atTop (𝓝 0) := hPoint x (a/2) (by positivity)
  have hSum : Tendsto (fun n ↦ ∑ x ∈ S, μ (E n x)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum S (fun x _ ↦ hE x)
  filter_upwards [hSum.eventually_le_const hε₀] with n hn
  have hSub : {w | a ≤ ‖X n w-Y n w‖} ⊆
      ((X n ⁻¹' Aᶜ) ∪ (Y n ⁻¹' Bᶜ)) ∪ (⋃ x ∈ S, E n x) := by
    intro w hw
    by_cases ha' : X n w ∈ A
    · by_cases hb' : Y n w ∈ B
      · obtain ⟨x,hx⟩ := mem_iUnion.mp (hS
          (show (X n w,Y n w) ∈ A ×ˢ B ∩ D from ⟨⟨ha',hb'⟩,hw⟩))
        obtain ⟨hxS,hxU⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxS,
          (show a/2 < |X n w x-Y n w x| from hxU).le⟩⟩)
      · exact Or.inl (Or.inr hb')
    · exact Or.inl (Or.inl ha')
  have hAc : μ (X n ⁻¹' Aᶜ) ≤ ε/3 := by
    rw [← Measure.map_apply (hX n) hA.isClosed.measurableSet.compl]
    exact hAT _ (mem_range_self n)
  have hBc : μ (Y n ⁻¹' Bᶜ) ≤ ε/3 := by
    rw [← Measure.map_apply (hY n) hB.isClosed.measurableSet.compl]
    exact hBT _ (mem_range_self n)
  calc
    _ ≤ μ (((X n ⁻¹' Aᶜ) ∪ (Y n ⁻¹' Bᶜ)) ∪ (⋃ x ∈ S, E n x)) := measure_mono hSub
    _ ≤ (μ (X n ⁻¹' Aᶜ)+μ (Y n ⁻¹' Bᶜ)) + ∑ x ∈ S, μ (E n x) :=
      (measure_union_le ..).trans
        (add_le_add (measure_union_le ..) (measure_biUnion_finset_le S _))
    _ ≤ ε/3+ε/3+ε/3 := add_le_add (add_le_add hAc hBc) hn
    _ = ε := by
      rw [← ENNReal.add_div,← ENNReal.add_div,show ε+ε+ε = ε*3 by
        rw [show (3:ℝ≥0∞) = 1+1+1 by norm_num,mul_add,mul_add,mul_one],
        ENNReal.mul_div_cancel_right (by norm_num : (3:ℝ≥0∞) ≠ 0) (by norm_num)]

end HalfSpaceKPZ
