module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Replacing local factors of a finite product by their exterior averages -/

noncomputable section
public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ

/-- If each local factor has the stated integral identity against its exterior
and the other raw or averaged factors are visible from that exterior,
all the factors can be replaced simultaneously under the integral. -/
theorem lintegral_prod_eq_of_local_exterior {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (E : ∀ i, Ω → X i) (F G : I → Ω → ℝ≥0∞)
    (hAverage : ∀ i (w : X i → ℝ≥0∞), Measurable w →
      (∫⁻ ω, w (E i ω) * F i ω ∂μ) = ∫⁻ ω, w (E i ω) * G i ω ∂μ)
    (hF : ∀ i j, j ≠ i → ∃ H : X i → ℝ≥0∞, Measurable H ∧ (∀ ω, H (E i ω) = F j ω))
    (hG : ∀ i j, j ≠ i → ∃ H : X i → ℝ≥0∞, Measurable H ∧ (∀ ω, H (E i ω) = G j ω))
    (u : Ω → ℝ≥0∞)
    (hU : ∀ i, ∃ U : X i → ℝ≥0∞, Measurable U ∧ (∀ ω, U (E i ω) = u ω)) :
    (∫⁻ ω, u ω * ∏ i, F i ω ∂μ) = ∫⁻ ω, u ω * ∏ i, G i ω ∂μ := by
  classical
  let A (s : Finset I) (j : I) (ω : Ω) := if j ∈ s then G j ω else F j ω
  have hStep (s : Finset I) (i : I) (hi : i ∉ s) :
      (∫⁻ ω, u ω * ∏ j, A s j ω ∂μ) = ∫⁻ ω, u ω * ∏ j, A (insert i s) j ω ∂μ := by
    let t := Finset.univ.erase i
    have hij (j : t) : j.val ≠ i := (Finset.mem_erase.mp j.property).1
    have hVis (j : t) : ∃ H : X i → ℝ≥0∞, Measurable H ∧ (∀ ω, H (E i ω) = A s j.val ω) := by
      by_cases h : j.val ∈ s
      · simpa only [A, ite_eq_left h] using hG i j.val (hij j)
      · simpa only [A, ite_eq_right h] using hF i j.val (hij j)
    choose V mV hV using hVis
    obtain ⟨U,mU,hU⟩ := hU i
    let W (z : X i) := U z * ∏ j : t, V j z
    have mW : Measurable W := mU.mul (Finset.measurable_prod _ fun j _ ↦ mV j)
    have hWt (ω : Ω) : W (E i ω) = u ω * ∏ j ∈ t, A s j ω := by
      simp only [W, hU, hV]
      rw [Finset.prod_coe_sort t (fun j ↦ A s j ω)]
    have hBefore (ω : Ω) : u ω * ∏ j, A s j ω = W (E i ω) * F i ω := by
      rw [hWt]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [A, hi, ite_false, t, mul_assoc]
    have hAfter (ω : Ω) : u ω * ∏ j, A (insert i s) j ω = W (E i ω) * G i ω := by
      rw [hWt]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      have hSame : (∏ j ∈ t, A (insert i s) j ω) = ∏ j ∈ t, A s j ω := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simp only [A, Finset.mem_insert, hji, false_or]
      rw [hSame]
      simp only [A, Finset.mem_insert, true_or, ite_true, t, mul_assoc]
    simp_rw [hBefore, hAfter]
    exact hAverage i W mW
  have hAll (s : Finset I) :
      (∫⁻ ω, u ω * ∏ i, F i ω ∂μ) = ∫⁻ ω, u ω * ∏ j, A s j ω ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp only [A, Finset.notMem_empty, ite_false]
    | insert i s hi ih => exact ih.trans (hStep s i hi)
  simpa only [A, Finset.mem_univ, ite_true] using hAll Finset.univ

end HalfSpaceKPZ
