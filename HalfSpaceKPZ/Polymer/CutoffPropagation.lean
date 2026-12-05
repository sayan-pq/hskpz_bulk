module

public import HalfSpaceKPZ.Polymer.CompactExtendedKernelMap

/-! # Propagators on exhausting spatial cutoffs -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Dominated convergence for integrands and an exhausting restriction. -/
theorem tendsto_integral_restrict_of_dominated {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : ℕ → Set X) (mA : ∀ n, MeasurableSet (A n))
    (hA : ∀ x, ∀ᶠ n in atTop, x ∈ A n) (f : ℕ → X → ℝ) (g w : X → ℝ)
    (mw : Integrable w μ) (hw : ∀ x, 0 ≤ w x) (mf : ∀ n, Measurable (f n))
    (hB : ∀ n x, ‖f n x‖ ≤ w x)
    (ht : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x in A n, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have he (n : ℕ) : (∫ x in A n, f n x ∂μ) = ∫ x, (A n).indicator (f n) x ∂μ :=
    (integral_indicator (mA n)).symm
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence w
    (Eventually.of_forall fun n ↦ ((mf n).indicator (mA n)).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_) mw
    (Eventually.of_forall fun x ↦ (ht x).congr' ?_)
  · change ‖(A n).indicator (f n) x‖ ≤ w x
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem hx]
      exact hB n x
    · rw [indicator_of_notMem hx, norm_zero]
      exact hw x
  · exact (hA x).mono fun n hn ↦ (indicator_of_mem hn _).symm

section ProductEnvelope

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hI : Integrable (fun x ↦ w x*w x) μ)
  (B : X → X → ℝ) (C : ℝ) (hC : 0 ≤ C)
  (hB : ∀ x y, ‖B x y‖ ≤ C*w x*w y)

include hw hI in
private theorem norm_integral_le_product_envelope (ν : Measure X) (hν : ν ≤ μ)
    (f : X → ℝ) (b : ℝ) (hb : 0 ≤ b) (hf : ∀ z, ‖f z‖ ≤ b*(w z*w z)) :
    ‖∫ z, f z ∂ν‖ ≤ b*(∫ z, w z*w z ∂μ) := by
  have h := (hI.const_mul b)
  calc
    _ ≤ ∫ z, b*(w z*w z) ∂ν :=
      norm_integral_le_of_norm_le (h.mono_measure hν) (Eventually.of_forall hf)
    _ ≤ ∫ z, b*(w z*w z) ∂μ :=
      integral_mono_measure hν (Eventually.of_forall fun z ↦ mul_nonneg hb (mul_nonneg (hw z) (hw z))) h
    _ = _ := integral_const_mul b _

include hw hI hC hB in
/-- All truncated propagators share a product envelope independent of the cutoff. -/
theorem norm_kernelPropagation_le_product_envelope (ν : Measure X) (hν : ν ≤ μ)
    (m : ℕ) (x y : X) :
    ‖kernelPropagation ν B m x y‖ ≤ C*(C*(∫ z, w z*w z ∂μ))^m*w x*w y := by
  let I := ∫ z, w z*w z ∂μ
  have hI₀ : 0 ≤ I := integral_nonneg (fun z ↦ mul_nonneg (hw z) (hw z))
  induction m generalizing x y with
  | zero =>
    change ‖B x y‖ ≤ C*(C*I)^0*w x*w y
    simpa only [pow_zero,mul_one] using hB x y
  | succ m ih =>
    let D := C*(C*I)^m
    have hD : 0 ≤ D := by positivity
    have hE : 0 ≤ C*D*w x*w y := mul_nonneg (mul_nonneg (mul_nonneg hC hD) (hw x)) (hw y)
    have hPt (z : X) :
        ‖B x z * kernelPropagation ν B m z y‖ ≤ (C*D*w x*w y)*(w z*w z) := by
      rw [norm_mul]
      calc
        _ ≤ (C*w x*w z)*(D*w z*w y) :=
          mul_le_mul (hB x z) (ih z y) (norm_nonneg _) (mul_nonneg (mul_nonneg hC (hw x)) (hw z))
        _ = _ := by ring
    change ‖∫ z, B x z*kernelPropagation ν B m z y ∂ν‖ ≤ _
    exact (norm_integral_le_product_envelope μ w hw hI ν hν _ _ hE hPt).trans_eq (by
      change C*D*w x*w y*I = _
      dsimp only [D]
      rw [pow_succ]
      ring)

variable [SigmaFinite μ]

include hw hI hC hB in
/-- Every fixed propagation converges as the spatial cutoff exhausts the space. -/
theorem tendsto_kernelPropagation_restrict_of_product_envelope
    (A : ℕ → Set X) (mA : ∀ n, MeasurableSet (A n)) (hA : ∀ x, ∀ᶠ n in atTop, x ∈ A n)
    (mB : Measurable (Function.uncurry B)) (m : ℕ) (x y : X) :
    Tendsto (fun n ↦ kernelPropagation (μ.restrict (A n)) B m x y) atTop
      (𝓝 (kernelPropagation μ B m x y)) := by
  let I := ∫ z, w z*w z ∂μ
  have hI₀ : 0 ≤ I := integral_nonneg (fun z ↦ mul_nonneg (hw z) (hw z))
  induction m generalizing x y with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    let D := C*(C*I)^m
    have hD : 0 ≤ D := by positivity
    let f (n : ℕ) (z : X) := B x z * kernelPropagation (μ.restrict (A n)) B m z y
    let g (z : X) := B x z * kernelPropagation μ B m z y
    let e (z : X) := (C*D*w x*w y)*(w z*w z)
    change Tendsto (fun n ↦ ∫ z in A n, f n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ))
    refine tendsto_integral_restrict_of_dominated μ A mA hA f g e (hI.const_mul _)
      (fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hD) (hw x)) (hw y))
        (mul_nonneg (hw z) (hw z))) (fun n ↦ ?_) (fun n z ↦ ?_) (fun z ↦ ?_)
    · exact (mB.comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_kernelPropagation (μ.restrict (A n)) B mB m).comp
          (measurable_id.prodMk measurable_const))
    · change ‖B x z * kernelPropagation (μ.restrict (A n)) B m z y‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ (C*w x*w z)*(D*w z*w y) := mul_le_mul (hB x z)
          (norm_kernelPropagation_le_product_envelope μ w hw hI B C hC hB _ Measure.restrict_le_self m z y)
          (norm_nonneg _) (mul_nonneg (mul_nonneg hC (hw x)) (hw z))
        _ = _ := by dsimp [e]; ring
    · exact tendsto_const_nhds.mul (ih z y)

end ProductEnvelope

end HalfSpaceKPZ.Polymer
