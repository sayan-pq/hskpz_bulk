module

public import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # A normalized conditional probe with an asymptotically certain extra constraint -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- Conditioning on a positive-mass set preserves probability-one events. -/
theorem cond_eq_one_of_event_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A D : Set Ω} (mA : MeasurableSet A)
    (mD : MeasurableSet D) (hA : P A ≠ 0) (hD : P D = 1) : P[D | A] = 1 := by
  have hDc : P Dᶜ = 0 := by
    rw [measure_compl mD (measure_ne_top P _),measure_univ,hD,tsub_self]
  have hI : P (A ∩ D) = P A := by
    have h := measure_inter_add_sdiff (μ := P) A mD
    rw [Set.sdiff_eq,measure_mono_null inter_subset_right hDc,add_zero] at h
    exact h
  rw [cond_apply mA,hI,ENNReal.inv_mul_cancel hA (measure_ne_top P _)]

theorem tendsto_inter_of_tendsto_measure_one {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (O L : ℕ → Set Ω)
    (mO : ∀ n, MeasurableSet (O n)) {q : ℝ≥0∞}
    (hO : Tendsto (fun n ↦ P n (O n)) atTop (𝓝 1))
    (hL : Tendsto (fun n ↦ P n (L n)) atTop (𝓝 q)) :
    Tendsto (fun n ↦ P n (O n ∩ L n)) atTop (𝓝 q) := by
  have hC : Tendsto (fun n ↦ P n (O n)ᶜ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hO (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h
    refine h.congr fun n ↦ ?_
    rw [measure_compl (mO n) (measure_ne_top _ _), measure_univ]
  have hLow := ENNReal.Tendsto.sub hL hC (Or.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at hLow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hL ?_
    (Eventually.of_forall fun n ↦ measure_mono inter_subset_right)
  exact Eventually.of_forall fun n ↦ by
    have h := le_measure_sdiff (μ := P n) (s₁ := L n) (s₂ := (O n)ᶜ)
    simpa only [Set.sdiff_eq, compl_compl, inter_comm (L n)] using h

/-- Let `O` be an ordering constraint and `L` the wall-avoidance constraint.
If ordering has probability tending to one both freely and conditional on
the dip `D`, the dip under `O ∩ L` divided by its reference probability
under `O` has the limit of the wall-avoidance probability given the dip. -/
theorem tendsto_conditionedProbeRatio_of_ordering {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (O L D : ℕ → Set Ω)
    (mO : ∀ n, MeasurableSet (O n)) (mL : ∀ n, MeasurableSet (L n)) (mD : ∀ n, MeasurableSet (D n))
    (hD : ∀ n, P (D n) ≠ 0) {q : ℝ≥0∞}
    (hO : Tendsto (fun n ↦ P (O n)) atTop (𝓝 1))
    (hL : Tendsto (fun n ↦ P (L n)) atTop (𝓝 1))
    (hOD : Tendsto (fun n ↦ P[O n | D n]) atTop (𝓝 1))
    (hLD : Tendsto (fun n ↦ P[L n | D n]) atTop (𝓝 q)) :
    Tendsto (fun n ↦ P[D n | O n ∩ L n] / P[D n | O n]) atTop (𝓝 q) := by
  let _ (n : ℕ) : IsProbabilityMeasure P[|D n] := cond_isProbabilityMeasure (hD n)
  have hA := tendsto_inter_of_tendsto_measure_one (fun _ ↦ P) O L mO hO hL
  have hAD := tendsto_inter_of_tendsto_measure_one (fun n ↦ P[|D n]) O L mO hOD hLD
  have hN := ENNReal.Tendsto.div hAD (Or.inr one_ne_zero) hA (Or.inl ENNReal.one_ne_top)
  have hR := ENNReal.Tendsto.div hOD (Or.inr one_ne_zero) hO (Or.inl ENNReal.one_ne_top)
  rw [div_one] at hN hR
  have h := ENNReal.Tendsto.div hN (Or.inr one_ne_zero) hR (Or.inl ENNReal.one_ne_top)
  rw [div_one] at h
  refine h.congr fun n ↦ ?_
  have hBayes (B : Set Ω) (mB : MeasurableSet B) : P[D n | B] = (P[B | D n] / P B) * P (D n) := by
    rw [← ENNReal.mul_div_right_comm, cond_mul_eq_inter (mD n), cond_apply mB, inter_comm B,
      ENNReal.div_eq_inv_mul]
  rw [hBayes _ ((mO n).inter (mL n)), hBayes _ (mO n),
    ENNReal.mul_div_mul_right _ _ (hD n) (measure_ne_top P _)]

end HalfSpaceKPZ
