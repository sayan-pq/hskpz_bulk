import SixVertexJams.BoundedTensorMeasureExt
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite product measures determined by tensor observations

For a finite measure on a product, weighting by a bounded continuous
test on one coordinate leaves a finite measure on the other
coordinates. This reduces the finite product case to binary measure
extensionality.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped BoundedContinuousFunction ENNReal

noncomputable section

theorem measure_eq_of_finite_tensor {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {m : ℕ} {μ ν : Measure (Fin m → X)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (f : Fin m → X →ᵇ ℝ),
      (∫ x, ∏ i, f i (x i) ∂μ) = ∫ x, ∏ i, f i (x i) ∂ν) : μ = ν := by
  induction m with
  | zero =>
    have h₁ := h (fun _ => 1)
    simp only [Finset.univ_eq_empty,Finset.prod_empty,integral_const,smul_eq_mul,mul_one,
      measureReal_def] at h₁
    have hU : μ univ = ν univ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h₁
    apply Measure.ext
    intro S _
    rcases eq_empty_or_nonempty S with hS|⟨x,hx⟩
    · simp [hS]
    · have hS : S = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
      simpa only [hS] using hU
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0
    let μ' := μ.map e
    let ν' := ν.map e
    haveI : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map _ _
    haveI : IsFiniteMeasure ν' := Measure.isFiniteMeasure_map _ _
    have hTensor (g : X →ᵇ ℝ) (f : Fin m → X →ᵇ ℝ) :
        (∫ z : X × (Fin m → X), g z.1 * ∏ i, f i (z.2 i) ∂μ') =
          ∫ z : X × (Fin m → X), g z.1 * ∏ i, f i (z.2 i) ∂ν' := by
      have hMeas : Measurable (fun z : X × (Fin m → X) => g z.1 * ∏ i, f i (z.2 i)) :=
        (g.continuous.measurable.comp measurable_fst).mul
          (Finset.measurable_fun_prod _ fun i _ =>
            (f i).continuous.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
      unfold μ' ν'
      rw [integral_map e.measurable.aemeasurable hMeas.aestronglyMeasurable,
        integral_map e.measurable.aemeasurable hMeas.aestronglyMeasurable]
      have hr (x : Fin (m+1) → X) :
          (∏ i, (@Fin.cons m (fun _ => X →ᵇ ℝ) g f) i (x i)) =
            g (e x).1 * ∏ i, f i ((e x).2 i) := by
        rw [Fin.prod_univ_succ]
        simp [e,MeasurableEquiv.piFinSuccAbove,Fin.tail_def]
      simpa only [hr] using h (@Fin.cons m (fun _ => X →ᵇ ℝ) g f)
    have hMap : μ' = ν' := by
      apply SixVertexJams.measure_ext_of_nonneg_boundedContinuous_tensor
      intro g F hg _
      let w := fun z : X × (Fin m → X) => ENNReal.ofReal (g z.1)
      have hW : Measurable w := ENNReal.measurable_ofReal.comp (g.continuous.measurable.comp measurable_fst)
      let Q (ρ : Measure (X × (Fin m → X))) : Measure (Fin m → X) :=
        (ρ.withDensity w).map Prod.snd
      haveI hQF (ρ : Measure (X × (Fin m → X))) [IsFiniteMeasure ρ] : IsFiniteMeasure (Q ρ) := by
        constructor
        unfold Q
        rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,
          withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
        refine (lintegral_mono (g := fun _ : X × (Fin m → X) => ENNReal.ofReal ‖g‖) fun z =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
            (BoundedContinuousFunction.norm_coe_le_norm g z.1))).trans_lt ?_
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ univ)
      have hQIntegral (ρ : Measure (X × (Fin m → X))) {A : (Fin m → X) → ℝ}
          (hA : Measurable A) :
          (∫ x, A x ∂Q ρ) = ∫ z : X × (Fin m → X), g z.1 * A z.2 ∂ρ := by
        unfold Q
        rw [integral_map measurable_snd.aemeasurable hA.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hW (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        simp only [w,ENNReal.toReal_ofReal (hg _),smul_eq_mul]
      have hQ : Q μ' = Q ν' := by
        apply ih
        intro f
        have hF : Measurable (fun y : Fin m → X => ∏ i, f i (y i)) :=
          Finset.measurable_fun_prod _ fun i _ => (f i).continuous.measurable.comp (measurable_pi_apply i)
        rw [hQIntegral μ' hF,hQIntegral ν' hF]
        exact hTensor g f
      rw [← hQIntegral μ' F.continuous.measurable,← hQIntegral ν' F.continuous.measurable,hQ]
    have he : (e.symm : X × (Fin m → X) → Fin (m+1) → X) ∘ e = id :=
      funext e.symm_apply_apply
    have h := congrArg (fun ρ => ρ.map e.symm) hMap
    simpa only [μ',ν',Measure.map_map e.symm.measurable e.measurable,he,Measure.map_id] using h

end

end AggarwalHuang
