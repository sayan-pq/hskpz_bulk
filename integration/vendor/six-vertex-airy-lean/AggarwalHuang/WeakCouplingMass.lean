import AggarwalHuang.WeakClosedCouplings
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Passing a probability bound to a closed coupling relation
-/

namespace AggarwalHuang

open Filter Set MeasureTheory SixVertexJams
open scoped ENNReal Topology

noncomputable section

/-- A sequence of couplings with fixed marginals and growing
probability of closed neighborhoods gives a coupling of the
closed set with the limiting probability. -/
theorem exists_coupling_of_closedNeighborhoods
    {X Y : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {C : Set (X × Y)} (hC : IsClosed C)
    (a : ℝ)
    (hCouple : ∀ δ : ℝ, 0 < δ → ∃ κ : ProbabilityMeasure (X × Y),
      κ.toMeasure.fst = μ.toMeasure ∧ κ.toMeasure.snd = ν.toMeasure ∧
        ENNReal.ofReal (a-δ) ≤ κ.toMeasure (Metric.cthickening δ C)) :
    ∃ κ : ProbabilityMeasure (X × Y),
      κ.toMeasure.fst = μ.toMeasure ∧ κ.toMeasure.snd = ν.toMeasure ∧
        ENNReal.ofReal a ≤ κ.toMeasure C := by
  let d (i : ℕ) := 1/((i:ℝ)+1)
  have hd (i : ℕ) : 0 < d i := Nat.one_div_pos_of_nat
  have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose κ hLf hRf hGood using fun i => hCouple (d i) (hd i)
  have hLeft (i : ℕ) : (κ i).map Prod.fst = μ :=
    Subtype.ext (hLf i)
  have hRight (i : ℕ) : (κ i).map Prod.snd = ν :=
    Subtype.ext (hRf i)
  have hL : IsTightMeasureSet (range fun i => ((κ i : ProbabilityMeasure (X × Y)) : Measure (X × Y)).map Prod.fst) := by
    have hT : Tendsto (fun i => (κ i).map Prod.fst) atTop (𝓝 μ) := by
      simp only [hLeft,tendsto_const_nhds]
    simpa only [ProbabilityMeasure.toMeasure_map] using isTightMeasureSet_of_weak hT
  have hR : IsTightMeasureSet (range fun i => ((κ i : ProbabilityMeasure (X × Y)) : Measure (X × Y)).map Prod.snd) := by
    have hT : Tendsto (fun i => (κ i).map Prod.snd) atTop (𝓝 ν) := by
      simp only [hRight,tendsto_const_nhds]
    simpa only [ProbabilityMeasure.toMeasure_map] using isTightMeasureSet_of_weak hT
  obtain ⟨ρ,ψ,hψ,hρ⟩ := exists_weakSubsequence_of_tight κ
    (tight_coupling_sequence_of_projections hL hR)
  have hPL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (κ ∘ ψ) ρ hρ continuous_fst
  have hPR := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (κ ∘ ψ) ρ hρ continuous_snd
  simp only [Function.comp_apply,hLeft] at hPL
  simp only [Function.comp_apply,hRight] at hPR
  have hμ : ρ.map Prod.fst = μ :=
    tendsto_nhds_unique hPL tendsto_const_nhds
  have hν : ρ.map Prod.snd = ν :=
    tendsto_nhds_unique hPR tendsto_const_nhds
  refine ⟨ρ,congrArg ProbabilityMeasure.toMeasure hμ,congrArg ProbabilityMeasure.toMeasure hν,?_⟩
  have hT : Tendsto (d ∘ ψ) atTop (𝓝 0) := hdlim.comp hψ.tendsto_atTop
  have hNear {δ : ℝ} (hδ : 0 < δ) : ENNReal.ofReal a ≤ ρ.toMeasure (Metric.cthickening δ C) := by
    have hLim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ
      (Metric.isClosed_cthickening (δ := δ) (E := C))
    have hEach (i : ℕ) : ENNReal.ofReal (a-d i) ≤ ρ.toMeasure (Metric.cthickening δ C) := by
      have hEv : ∀ᶠ j in atTop,
          ENNReal.ofReal (a-d i) ≤ (κ (ψ j)).toMeasure (Metric.cthickening δ C) := by
        filter_upwards [hT.eventually_lt_const (lt_min hδ (hd i))] with j hj
        change d (ψ j) < min δ (d i) at hj
        exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left (hj.le.trans (min_le_right ..)) a)).trans
          ((hGood _).trans (measure_mono (Metric.cthickening_mono
            (hj.le.trans (min_le_left ..)) C)))
      exact (le_limsup_of_frequently_le' hEv.frequently).trans hLim
    have hA : Tendsto (fun i => ENNReal.ofReal (a-d i)) atTop (𝓝 (ENNReal.ofReal a)) := by
      simpa only [sub_zero] using! (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.sub hdlim)
    exact le_of_tendsto hA (Eventually.of_forall hEach)
  have hClosed : C = ⋂ i, Metric.cthickening (d i) C := by
    have hB : ∀ ε : ℝ, 0 < ε → (range d ∩ Ioc 0 ε).Nonempty := by
      intro ε hε
      obtain ⟨i,hi⟩ := (hdlim.eventually_lt_const hε).exists
      exact ⟨d i,mem_range_self _,hd i,hi.le⟩
    exact hC.closure_eq.symm.trans
      (by simpa only [biInter_range] using Metric.closure_eq_iInter_cthickening' C (range d) hB)
  have hAnti : Antitone (fun i => Metric.cthickening (d i) C) := by
    intro i j hij
    have hD : d j ≤ d i := one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast hij) 1)
    exact Metric.cthickening_mono hD C
  rw [hClosed,hAnti.measure_iInter (fun _ => Metric.isClosed_cthickening.nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩]
  exact le_iInf fun i => hNear (hd i)

end
end AggarwalHuang
