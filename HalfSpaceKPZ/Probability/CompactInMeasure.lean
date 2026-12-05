module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform convergence in probability from pointwise coupling and moduli -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- An almost-everywhere continuous real field on a compact metric space has
a probabilistic modulus of continuity. Countably many pairs suffice to
measure the event with strict inequalities. -/
theorem exists_modulus_of_ae_continuous {E Ω : Type*} [MetricSpace E] [CompactSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (Y : E → Ω → ℝ)
    (hY : ∀ e, AEMeasurable (Y e) μ) (hCont : ∀ᵐ ω ∂μ, Continuous (fun e ↦ Y e ω))
    {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ μ {ω | ∃ s t : E, dist s t < δ ∧ η < |Y s ω-Y t ω|} ≤ ε := by
  classical
  by_cases hE : Nonempty E
  · let _ := hE
    let d := TopologicalSpace.denseSeq E
    have hd := TopologicalSpace.denseRange_denseSeq E
    let δ (n : ℕ) := 1/((n:ℝ)+1)
    have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
    have hδLim : Tendsto δ atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop := by
        refine tendsto_atTop.mpr fun b ↦ ?_
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with n hn
        linarith
      simpa only [δ,one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp h)
    let A (n : ℕ) := ⋃ i : ℕ, ⋃ j : ℕ,
      if dist (d i) (d j) < δ n then {ω | η < |Y (d i) ω-Y (d j) ω|} else ∅
    have hA : ∀ n, NullMeasurableSet (A n) μ := by
      intro n
      apply NullMeasurableSet.iUnion fun i ↦ NullMeasurableSet.iUnion fun j ↦ ?_
      split
      · exact nullMeasurableSet_lt aemeasurable_const
          (continuous_abs.measurable.comp_aemeasurable ((hY (d i)).sub (hY (d j))))
      · exact MeasurableSet.empty.nullMeasurableSet
    have hEq (n : ℕ) (ω : Ω) : ω ∈ A n ↔ ∃ i j : ℕ,
        dist (d i) (d j) < δ n ∧ η < |Y (d i) ω-Y (d j) ω| := by
      simp only [A,mem_iUnion]
      refine exists_congr fun i ↦ exists_congr fun j ↦ ?_
      by_cases h : dist (d i) (d j) < δ n <;> simp [h]
    have hAnti : Antitone A := by
      intro n m hnm ω hω
      obtain ⟨i,j,hij,hYij⟩ := (hEq m ω).mp hω
      have hden : (n:ℝ) ≤ m := Nat.cast_le.mpr hnm
      have hδ' : δ m ≤ δ n := one_div_le_one_div_of_le (by positivity) (by linarith)
      exact (hEq n ω).mpr ⟨i,j,hij.trans_le hδ',hYij⟩
    have hZero : μ (⋂ n, A n) = 0 := by
      have hAE : ∀ᵐ ω ∂μ, ω ∉ ⋂ n, A n := by
        filter_upwards [hCont] with ω hω
        obtain ⟨u,hu,hDist⟩ := Metric.uniformContinuous_iff.mp
          (CompactSpace.uniformContinuous_of_continuous hω) η hη
        obtain ⟨n,hn⟩ := (hδLim.eventually_lt_const hu).exists
        intro hω'
        obtain ⟨i,j,hij,hYij⟩ := (hEq n ω).mp (mem_iInter.mp hω' n)
        have hlt := hDist (hij.trans hn)
        rw [Real.dist_eq] at hlt
        exact hYij.not_gt hlt
      simpa only [ae_iff,not_not,ofPred_mem_eq] using hAE
    have hLim := tendsto_measure_iInter_atTop hA hAnti ⟨0,measure_ne_top _ _⟩
    rw [hZero] at hLim
    obtain ⟨n,hn⟩ := (hLim.eventually_lt_const hε).exists
    refine ⟨δ n,hδ n,?_⟩
    refine (measure_mono_ae ?_).trans hn.le
    filter_upwards [hCont] with ω hω hBad
    obtain ⟨s,t,hst,hYst⟩ := hBad
    let U := {q : E × E | dist q.1 q.2 < δ n ∧ η < |Y q.1 ω-Y q.2 ω|}
    have hU : IsOpen U := (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const ((((hω.comp continuous_fst).sub (hω.comp continuous_snd)).abs)))
    obtain ⟨q,hq,⟨ij,hij⟩⟩ := (hd.prodMap hd).inter_open_nonempty U hU ⟨(s,t),hst,hYst⟩
    subst q
    exact (hEq n ω).mpr ⟨ij.1,ij.2,hq.1,hq.2⟩
  · have : IsEmpty E := not_nonempty_iff.mp hE
    exact ⟨1,zero_lt_one,by simp⟩

/-- Uniform spatial convergence in probability follows from pointwise
convergence on the same probability space and a common spatial modulus. -/
theorem tendsto_measure_uniform_error_of_pointwise {E Ω : Type*} [MetricSpace E] [CompactSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (X : ℕ → E → Ω → ℝ) (Y : E → Ω → ℝ)
    (hPoint : ∀ e, TendstoInMeasure μ (fun n ↦ X n e) atTop (Y e))
    (hY : ∀ e, AEMeasurable (Y e) μ) (hCont : ∀ᵐ ω ∂μ, Continuous (fun e ↦ Y e ω))
    (hMod : ∀ η : ℝ, 0 < η → ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ s t : E, dist s t < δ ∧ η < |X n s ω-X n t ω|} ≤ ε)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n ↦ μ {ω | ∃ s : E, a ≤ |X n s ω-Y s ω|}) atTop (𝓝 0) := by
  classical
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let η := a/4
  have hη : 0 < η := by unfold η; positivity
  have hε₀ : 0 < ε/3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δX,hδX,hX⟩ := hMod η hη (ε/3) hε₀
  obtain ⟨δY,hδY,hY'⟩ := exists_modulus_of_ae_continuous Y hY hCont hη hε₀
  let δ := min δX δY
  have hδ : 0 < δ := lt_min hδX hδY
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover (fun s : E ↦ Metric.ball s δ)
    (fun _ ↦ Metric.isOpen_ball) (fun s _ ↦ mem_iUnion.mpr ⟨s,Metric.mem_ball_self hδ⟩)
  let BX (n : ℕ) := {ω | ∃ s t, dist s t < δX ∧ η < |X n s ω-X n t ω|}
  let BY := {ω | ∃ s t, dist s t < δY ∧ η < |Y s ω-Y t ω|}
  let BP (n : ℕ) (e : E) := {ω | η ≤ |X n e ω-Y e ω|}
  have hP (e : E) : Tendsto (fun n ↦ μ (BP n e)) atTop (𝓝 0) := by
    simpa only [BP,Real.dist_eq] using (tendstoInMeasure_iff_dist.mp (hPoint e)) η hη
  have hPS : Tendsto (fun n ↦ ∑ e ∈ A, μ (BP n e)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum A (fun e _ ↦ hP e)
  filter_upwards [hX,hPS.eventually_le_const hε₀] with n hn hPn
  have hSub : {ω | ∃ s : E, a ≤ |X n s ω-Y s ω|} ⊆ (BX n ∪ BY) ∪ (⋃ e ∈ A, BP n e) := by
    intro ω ⟨s,hs⟩
    by_contra hBad
    rw [mem_union,mem_union,not_or,not_or] at hBad
    obtain ⟨e,he⟩ := mem_iUnion.mp (hA (mem_univ s))
    obtain ⟨heA,heδ⟩ := mem_iUnion.mp he
    have hNear : dist s e < δ := Metric.mem_ball.mp heδ
    have hBX : |X n s ω-X n e ω| ≤ η := le_of_not_gt (fun hgt ↦ hBad.1.1 ⟨s,e,hNear.trans_le (min_le_left ..),hgt⟩)
    have hBY : |Y e ω-Y s ω| ≤ η := by
      rw [abs_sub_comm]
      exact le_of_not_gt (fun hgt ↦ hBad.1.2 ⟨s,e,hNear.trans_le (min_le_right ..),hgt⟩)
    have hBP : |X n e ω-Y e ω| < η := lt_of_not_ge (fun hge ↦ hBad.2 (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨heA,hge⟩⟩))
    have hT := abs_add_le (X n s ω-X n e ω) (X n e ω-Y s ω)
    have hT' := abs_add_le (X n e ω-Y e ω) (Y e ω-Y s ω)
    rw [sub_add_sub_cancel] at hT hT'
    dsimp only [η] at hBX hBY hBP
    linarith only [hBX,hBY,hBP,hT,hT',hs,ha]
  calc
    _ ≤ μ ((BX n ∪ BY) ∪ (⋃ e ∈ A, BP n e)) := measure_mono hSub
    _ ≤ (μ (BX n)+μ BY)+∑ e ∈ A, μ (BP n e) := (measure_union_le ..).trans
      (add_le_add (measure_union_le ..) (measure_biUnion_finset_le A _))
    _ ≤ ε/3+ε/3+ε/3 := add_le_add (add_le_add hn hY') hPn
    _ = ε := by
      rw [← ENNReal.add_div,← ENNReal.add_div,show ε+ε+ε = ε*3 by
        rw [show (3:ℝ≥0∞) = 1+1+1 by norm_num,mul_add,mul_add,mul_one],
        ENNReal.mul_div_cancel_right (by norm_num : (3:ℝ≥0∞) ≠ 0) (by norm_num)]

end HalfSpaceKPZ
