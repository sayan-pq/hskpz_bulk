import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Integration by the time assignments of a tuple

For finitely many discrete times and a common spatial reference
measure, a tuple integral is a finite sum of spatial integrals.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal

noncomputable section

private theorem measurable_tupleSection {ι κ X : Type*} [MeasurableSpace κ] [MeasurableSpace X]
    (τ : ι → κ) :
    Measurable (fun x : ι → X => fun i => (τ i,x i)) :=
  Measurable.of_eval fun i => measurable_const.prodMk (measurable_pi_apply i)

theorem measure_pi_count_prod_eq_sum_sections {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] :
    Measure.pi (fun _ : ι => (Measure.count : Measure κ).prod ν) =
      ∑ τ : ι → κ, (Measure.pi fun _ : ι => ν).map (fun x i => (τ i,x i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [Measure.finsetSum_apply]
  have hm (τ : ι → κ) :
      (Measure.pi fun _ : ι => ν).map (fun x i => (τ i,x i)) (univ.pi s) =
        ∏ i, ν ((Prod.mk (τ i)) ⁻¹' s i) := by
    rw [Measure.map_apply (measurable_tupleSection τ) (MeasurableSet.univ_pi hs)]
    rw [show (fun x : (ι → X) => fun i => (τ i,x i)) ⁻¹' (univ.pi s) =
      univ.pi (fun i => (Prod.mk (τ i)) ⁻¹' s i) by ext; simp]
    rw [Measure.pi_pi]
  have hP (i : ι) : (Measure.count.prod ν) (s i) = ∑ j : κ, ν ((Prod.mk j) ⁻¹' s i) := by
    rw [Measure.prod_apply (hs i),lintegral_count,tsum_fintype]
  simp_rw [hm,hP]
  exact (Fintype.prod_sum (fun i j => ν ((Prod.mk j) ⁻¹' s i))).symm

theorem lintegral_pi_count_prod_sections {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f : (ι → κ × X) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂Measure.pi (fun _ : ι => (Measure.count : Measure κ).prod ν)) =
      ∑ τ : ι → κ, ∫⁻ x, f (fun i => (τ i,x i)) ∂Measure.pi (fun _ : ι => ν) := by
  rw [measure_pi_count_prod_eq_sum_sections,lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun τ _ => lintegral_map hf (measurable_tupleSection τ)

end

end AggarwalHuang
