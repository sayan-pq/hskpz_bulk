module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith

/-! # Ergodicity from weak convergence of paired trajectories -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- A measure-preserving map is ergodic if its increasing iterates,
paired with the original state, converge weakly to an independent pair.
Inner regularity lets closed-set Portmanteau test any invariant event. -/
theorem ergodic_of_tendsto_pair_iterates
    {E : Type*} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed (E × E)]
    (μ : ProbabilityMeasure E) [Measure.InnerRegularCompactLTTop μ.toMeasure]
    {f : E → E} (hf : MeasurePreserving f μ.toMeasure μ.toMeasure)
    (hMix : Tendsto (fun n : ℕ ↦ μ.map (fun x ↦ (x,(f^[n]) x))) atTop (𝓝 (μ.prod μ))) :
    Ergodic f μ.toMeasure := by
  refine Ergodic.of_preimage_eq hf ?_
  intro S hS hInv
  have hInvN (n : ℕ) : (f^[n]) ⁻¹' S = S :=
    Function.IsFixedPt.preimage_iterate hInv n
  let Q (n : ℕ) (x : E) := (x,(f^[n]) x)
  have mQ n : Measurable (Q n) := measurable_id.prodMk (hf.iterate n).measurable
  have hBound : μ.toMeasure S ≤ μ.toMeasure S * μ.toMeasure S := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ≥0∞ := ((ε:ℝ≥0∞)/2)/2
    have hδ : 0 < δ := ENNReal.half_pos (ENNReal.half_pos (by exact_mod_cast hε.ne')).ne'
    obtain ⟨K,hKS,hK,hErr⟩ := hS.exists_isCompact_sdiff_lt (measure_ne_top μ.toMeasure S) hδ.ne'
    let U := K ×ˢ K
    have hU : IsClosed U := hK.isClosed.prod hK.isClosed
    have hPort := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hMix hU
    rw [ProbabilityMeasure.toMeasure_prod,show U = K ×ˢ K from rfl,Measure.prod_prod] at hPort
    have hProd : μ.toMeasure K * μ.toMeasure K ≤ μ.toMeasure S * μ.toMeasure S :=
      mul_le_mul' (measure_mono hKS) (measure_mono hKS)
    have hFinite : μ.toMeasure S * μ.toMeasure S ≠ ∞ := by
      rw [← Measure.prod_prod]
      exact measure_ne_top _ _
    have hSmall : μ.toMeasure S * μ.toMeasure S < μ.toMeasure S*μ.toMeasure S + δ :=
      ENNReal.lt_add_right hFinite hδ.ne'
    obtain ⟨n,hn⟩ := (eventually_lt_of_limsup_lt ((hPort.trans hProd).trans_lt hSmall)).exists
    change (μ.map (Q n)).toMeasure U < μ.toMeasure S*μ.toMeasure S + δ at hn
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (mQ n) hU.measurableSet] at hn
    have hSub : S ⊆ Q n ⁻¹' U ∪ ((S \ K) ∪ (f^[n]) ⁻¹' (S \ K)) := by
      intro x hx
      have hx' : (f^[n]) x ∈ S := by
        change x ∈ (f^[n]) ⁻¹' S
        rw [hInvN n]
        exact hx
      by_cases h₁ : x ∈ K
      · by_cases h₂ : (f^[n]) x ∈ K
        · exact Or.inl ⟨h₁,h₂⟩
        · exact Or.inr (Or.inr ⟨hx',h₂⟩)
      · exact Or.inr (Or.inl ⟨hx,h₁⟩)
    have hBad : μ.toMeasure ((S \ K) ∪ (f^[n]) ⁻¹' (S \ K)) ≤
        μ.toMeasure (S \ K) + μ.toMeasure (S \ K) := by
      refine (measure_union_le _ _).trans_eq ?_
      rw [(hf.iterate n).measure_preimage (hS.diff hK.measurableSet).nullMeasurableSet]
    have hA : μ.toMeasure S ≤ μ.toMeasure (Q n ⁻¹' U) +
        (μ.toMeasure (S \ K) + μ.toMeasure (S \ K)) :=
      (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hBad))
    have hBudget : δ+(δ+δ) ≤ (ε:ℝ≥0∞) := by
      have hTwo : δ+δ=(ε:ℝ≥0∞)/2 := ENNReal.add_halves _
      have hδ' : δ ≤ (ε:ℝ≥0∞)/2 := (le_self_add : δ ≤ δ+δ).trans_eq hTwo
      calc
        _ ≤ (ε:ℝ≥0∞)/2+(ε:ℝ≥0∞)/2 := add_le_add hδ' hTwo.le
        _ = _ := ENNReal.add_halves _
    exact hA.trans ((add_le_add hn.le (add_le_add hErr.le hErr.le)).trans
      (by rw [add_assoc]; exact add_le_add_right hBudget _))
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h0 : μ.toMeasure S = 0
  · exact Or.inr (by rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using h0)
  · left
    apply (mem_ae_iff_prob_eq_one hS).mpr
    have hR := ENNReal.toReal_mono (show μ.toMeasure S*μ.toMeasure S ≠ ∞ by
      rw [← Measure.prod_prod]; exact measure_ne_top _ _) hBound
    rw [ENNReal.toReal_mul] at hR
    have hpos := ENNReal.toReal_pos h0 (measure_ne_top μ.toMeasure S)
    have hOne := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : μ.toMeasure S ≤ 1)
    rw [ENNReal.toReal_one] at hOne
    have hLower : 1 ≤ (μ.toMeasure S).toReal := by
      by_contra h
      exact (not_lt_of_ge hR) (by simpa only [mul_one] using mul_lt_mul_of_pos_left (not_le.mp h) hpos)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ.toMeasure S) ENNReal.one_ne_top).mp
      ((le_antisymm hOne hLower).trans ENNReal.toReal_one.symm)

end HalfSpaceKPZ
