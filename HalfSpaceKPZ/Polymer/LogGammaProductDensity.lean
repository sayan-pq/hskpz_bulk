module

public import HalfSpaceKPZ.Polymer.LogGammaDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Finite arrays of log-gamma coordinates -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem lintegral_fin_coordinate_prod (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let A (v : Fin n → ℝ) := ∏ i, f i.succ (v i)
    have hA : Measurable A :=
      Finset.measurable_prod _ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    have hm : MeasurePreserving E (Measure.pi μ) ((μ 0).prod (Measure.pi fun i ↦ μ i.succ)) :=
      measurePreserving_piFinSuccAbove μ 0
    let F (z : ℝ × (Fin n → ℝ)) := f 0 z.1 * A z.2
    have hF : Measurable F := ((hf 0).comp measurable_fst).mul (hA.comp measurable_snd)
    have hprod (v : Fin (n + 1) → ℝ) : (∏ i, f i (v i)) = F (E v) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hprod]
    change (∫⁻ x, F (E x) ∂Measure.pi μ) = _
    rw [hm.lintegral_comp hF, lintegral_prod _ hF.aemeasurable, Fin.prod_univ_succ]
    have hE (a : ℝ) : (∫⁻ v, F (a,v) ∂Measure.pi fun i ↦ μ i.succ) =
        f 0 a * (∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ) := by
      change (∫⁻ v, f 0 a * A v ∂Measure.pi fun i ↦ μ i.succ) = _
      rw [lintegral_const_mul _ hA, ih (fun i ↦ μ i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
    simp_rw [hE]
    rw [lintegral_mul_const _ (hf 0)]

private theorem lintegral_coordinate_prod {I : Type*} [Fintype I] (μ : I → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : I → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin I).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e
  have hm : MeasurePreserving E (Measure.pi fun i ↦ μ (e i)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  let F (x : I → ℝ) := ∏ i, f i (x i)
  have hF : Measurable F := Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
  rw [← hm.lintegral_comp hF]
  have hcomp (x : Fin (Fintype.card I) → ℝ) : F (E x) = ∏ i, f (e i) (x i) := by
    unfold F
    apply Fintype.prod_equiv e.symm
    intro i
    have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ ↦ ℝ) x (e.symm i)
    change f i ((E x) i) = f (e (e.symm i)) (x (e.symm i))
    rw [e.apply_symm_apply] at h ⊢
    rw [h]
  change (∫⁻ x, F (E x) ∂Measure.pi fun i ↦ μ (e i)) = _
  rw [lintegral_congr hcomp, lintegral_fin_coordinate_prod _ _ _ (fun i ↦ hf (e i))]
  exact e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂μ i)

/-- The product of scalar densities gives the exact joint density of
independent log coordinates. -/
theorem pi_withDensity_real {I : Type*} [Fintype I] (f : I → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (f i))] :
    Measure.pi (fun i ↦ (volume : Measure ℝ).withDensity (f i)) =
      (volume : Measure (I → ℝ)).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : I ↦ volume).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi, lintegral_coordinate_prod _ _ hf]
  simp_rw [withDensity_apply _ (hs _)]

/-- The independent inverse-gamma array after scaling coordinates and
taking logarithms. -/
theorem map_log_scale_inverseGammaPi {I : Type*} [Fintype I] (a c : I → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    (Measure.pi (fun i ↦ inverseGammaMeasure (a i))).map (fun x i ↦ Real.log (c i * x i)) =
      (volume : Measure (I → ℝ)).withDensity (fun y ↦ ∏ i, logInverseGammaDensity (a i) (c i) (y i)) := by
  let hprob (i : I) : IsProbabilityMeasure (inverseGammaMeasure (a i)) :=
    isProbabilityMeasure_inverseGammaMeasure (ha i)
  let hprob' (i : I) : IsProbabilityMeasure ((volume : Measure ℝ).withDensity
      (logInverseGammaDensity (a i) (c i))) := by
    rw [← map_log_scale_inverseGammaMeasure (hc i)]
    infer_instance
  have hm (i : I) : Measurable (fun x : ℝ ↦ Real.log (c i * x)) := by fun_prop
  rw [Measure.pi_map_pi (fun i ↦ (hm i).aemeasurable)]
  simp_rw [map_log_scale_inverseGammaMeasure (hc _)]
  exact pi_withDensity_real _ (fun i ↦ measurable_logInverseGammaDensity _ _)

end HalfSpaceKPZ.Polymer
