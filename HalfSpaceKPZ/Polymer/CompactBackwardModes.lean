module

public import HalfSpaceKPZ.Polymer.CompactExtendedKernelMap

/-! # Backward application of compact propagators to terminal modes -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Apply a successive-time propagator a prescribed number of times to an endpoint mode. -/
@[expose] def backwardMode {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → X → ℝ) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => g
  | m+1 => fun x ↦ ∫ z, B x z * backwardMode μ B g m z ∂μ

section Finite

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (B : X → X → ℝ) (g : X → ℝ)
  (mB : Measurable (Function.uncurry B)) (mg : Measurable g)
  (C D : ℝ) (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D)
  (hC : ∀ x y, ‖B x y‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D)

include mB mg hC₀ hC hD in
theorem backwardMode_succ_eq_integral_propagation (m : ℕ) (x : X) :
    backwardMode μ B g (m+1) x = ∫ y, kernelPropagation μ B m x y * g y ∂μ := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    let H (p : X × X) := B x p.1 * (kernelPropagation μ B m p.1 p.2 * g p.2)
    have hH : Measurable H :=
      ((mB.comp (measurable_const.prodMk measurable_id)).comp measurable_fst).mul
        ((measurable_kernelPropagation μ B mB m).mul (mg.comp measurable_snd))
    have hP (z y : X) : ‖kernelPropagation μ B m z y‖ ≤ C*(C*μ.real univ)^m :=
      norm_kernelPropagation_le μ (S := univ) (Eventually.of_forall fun _ ↦ mem_univ _)
        B hC₀ (fun x _ y _ ↦ hC x y) m z y (mem_univ _) (mem_univ _)
    have hInt : Integrable H (μ.prod μ) := by
      apply Integrable.of_bound hH.aestronglyMeasurable (C*((C*(C*μ.real univ)^m)*D))
      refine Eventually.of_forall fun p ↦ ?_
      simp only [H, norm_mul]
      exact mul_le_mul (hC x p.1) (mul_le_mul (hP p.1 p.2) (hD p.2) (norm_nonneg _)
        (mul_nonneg hC₀ (pow_nonneg (mul_nonneg hC₀ ENNReal.toReal_nonneg) _)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC₀
    calc
      backwardMode μ B g (m+1+1) x = ∫ z, ∫ y, H (z,y) ∂μ ∂μ := by
        change ∫ z, B x z * backwardMode μ B g (m+1) z ∂μ = _
        simp only [ih, ← integral_const_mul, H]
      _ = ∫ y, ∫ z, H (z,y) ∂μ ∂μ := integral_integral_swap hInt
      _ = ∫ y, kernelPropagation μ B (m+1) x y * g y ∂μ := by
        simp only [kernelPropagation, ← integral_mul_const, H, mul_assoc]

include mB mg hC₀ hC hD in
/-- The terminal endpoint mode is the sum of all backward applications. -/
theorem propagatedTerminal_eq_sum_backwardMode {ι : Type*} (G : ι → X → ℝ) (i : ι)
    (he : G i = g) (k : ℕ) (x : X) :
    propagatedTerminal μ B k G i x = G i x + ∑ m ∈ Finset.range k, backwardMode μ B g (m+1) x := by
  have hi (m : ℕ) : Integrable (fun y ↦ kernelPropagation μ B m x y*g y) μ := by
    refine Integrable.of_bound
      (((measurable_kernelPropagation μ B mB m).comp
        (measurable_const.prodMk measurable_id)).mul mg).aestronglyMeasurable
      ((C*(C*μ.real univ)^m)*D) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul
      (norm_kernelPropagation_le μ (S := univ) (Eventually.of_forall fun _ ↦ mem_univ _)
        B hC₀ (fun x _ y _ ↦ hC x y) m x y (mem_univ _) (mem_univ _)) (hD y) (norm_nonneg _)
      (mul_nonneg hC₀ (pow_nonneg (mul_nonneg hC₀ ENNReal.toReal_nonneg) _))
  simp only [propagatedTerminal, propagationSum, he, Finset.sum_mul,
    integral_finsetSum _ (fun m _ ↦ hi m),
    backwardMode_succ_eq_integral_propagation μ B g mB mg C D hC₀ hC hD]

include mB mg in
theorem measurable_backwardMode (m : ℕ) : Measurable (backwardMode μ B g m) := by
  induction m with
  | zero => exact mg
  | succ m ih =>
    exact (mB.mul (ih.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

include hC₀ hC hD in
theorem norm_backwardMode_le (m : ℕ) (x : X) :
    ‖backwardMode μ B g m x‖ ≤ D*(C*μ.real univ)^m := by
  induction m generalizing x with
  | zero =>
    change ‖g x‖ ≤ D*(C*μ.real univ)^0
    simpa only [pow_zero, mul_one] using hD x
  | succ m ih =>
    unfold backwardMode
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun z ↦ B x z * backwardMode μ B g m z)
      (C := C*(D*(C*μ.real univ)^m))
      (Eventually.of_forall fun z ↦ by
        rw [norm_mul]
        exact mul_le_mul (hC x z) (ih z) (norm_nonneg _) hC₀)
    exact h.trans_eq (by rw [pow_succ]; ring)

end Finite

end HalfSpaceKPZ.Polymer
