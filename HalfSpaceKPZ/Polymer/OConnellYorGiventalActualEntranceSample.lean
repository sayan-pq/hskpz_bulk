module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceInitialCoupling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Coupled entrance samples under the actual Brownian ensemble law -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The actual adjacent rows, extended measurably outside positive times. -/
@[expose] def oyActualEntranceRows (n : ℕ) (s : ℝ) (ω : OYBrownianSample) : OYGiventalRows n :=
  if 0 < s then (oyGiventalObservedUpper n s ω,oyGiventalObservedLower n s ω) else 0

theorem oyActualEntranceRows_of_pos (n : ℕ) {s : ℝ} (hs : 0 < s) (ω : OYBrownianSample) :
    oyActualEntranceRows n s ω = (oyGiventalObservedUpper n s ω,oyGiventalObservedLower n s ω) :=
  ite_eq_left hs

theorem measurable_oyActualEntranceRows (n : ℕ) (s : ℝ) : Measurable (oyActualEntranceRows n s) := by
  by_cases hs : 0 < s
  · have he := funext (oyActualEntranceRows_of_pos n hs)
    rw [he]
    exact (measurable_oyGiventalObservedUpper n hs).prodMk (measurable_oyGiventalObservedLower n hs)
  · have he : oyActualEntranceRows n s = fun _ ↦ 0 := by
      funext ω
      simp only [oyActualEntranceRows,ite_eq_right hs]
    rw [he]
    exact measurable_const

/-- Law of the two initial rows at a finite readout time. -/
@[expose] def oyActualEntranceRowsLaw (n : ℕ) (s : ℝ) : Measure (OYGiventalRows n) :=
  oyBrownianLaw.map (oyActualEntranceRows n s)

instance isProbabilityMeasure_oyActualEntranceRowsLaw (n : ℕ) (s : ℝ) :
    IsProbabilityMeasure (oyActualEntranceRowsLaw n s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_oyActualEntranceRows n s).aemeasurable).mpr inferInstance

abbrev OYEntrancePair (n : ℕ) := OYEntranceTriangle n × OYEntranceTriangle (n+1)

/-- Couple initial hidden triangles under the law of their actual top
and middle rows rather than conditioning on a deterministic driver. -/
theorem tendsto_oyActualEntranceTrianglePairError (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s ↦ ((oyActualEntranceRowsLaw n s).compProd (oyEntranceTrianglePairKernel n)).real
      {p | ε ≤ oyEntranceTrianglePairError n p}) (𝓝[>] 0) (𝓝 0) := by
  let A : Set (OYGiventalRows n × OYEntrancePair n) := {p | ε ≤ oyEntranceTrianglePairError n p}
  let B := oyEntranceTrianglePairKernel n
  let R := oyActualEntranceRows n
  let F (s : ℝ) (ω : OYBrownianSample) := (B (R s ω)).real (Prod.mk (R s ω) ⁻¹' A)
  have mA : MeasurableSet A := measurableSet_le measurable_const (measurable_oyEntranceTrianglePairError n)
  have mF (s : ℝ) : Measurable (F s) := by
    have m := (Kernel.measurable_kernel_prodMk_left (κ := B) mA).ennreal_toReal
    exact m.comp (measurable_oyActualEntranceRows n s)
  have hF (s : ℝ) (ω : OYBrownianSample) : F s ω ∈ Icc 0 1 := ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩
  have hi (s : ℝ) : Integrable (F s) oyBrownianLaw := Integrable.of_bound (mF s).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (hF s ω).1]; exact (hF s ω).2)
  have hEq (s : ℝ) : ((oyActualEntranceRowsLaw n s).compProd B).real A = ∫ ω, F s ω ∂oyBrownianLaw := by
    let G (p : OYGiventalRows n) := B p (Prod.mk p ⁻¹' A)
    have mG : Measurable G := Kernel.measurable_kernel_prodMk_left mA
    have hENN (ω : OYBrownianSample) : ENNReal.ofReal (F s ω) = G (R s ω) :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [Measure.real,Measure.compProd_apply mA,oyActualEntranceRowsLaw]
    change (∫⁻ p, G p ∂oyBrownianLaw.map (R s)).toReal = _
    rw [lintegral_map mG (measurable_oyActualEntranceRows n s)]
    change (∫⁻ ω, G (R s ω) ∂oyBrownianLaw).toReal = _
    simp_rw [← hENN,← ofReal_integral_eq_lintegral_ofReal (hi s) (ae_of_all _ fun ω ↦ (hF s ω).1),
      ENNReal.toReal_ofReal (integral_nonneg (fun ω ↦ (hF s ω).1))]
  change Tendsto (fun s ↦ ((oyActualEntranceRowsLaw n s).compProd B).real A) (𝓝[>] 0) (𝓝 0)
  simp_rw [hEq]
  have hT : Tendsto (fun s ↦ ∫ ω, F s ω ∂oyBrownianLaw) (𝓝[>] 0)
      (𝓝 (∫ _ : OYBrownianSample, (0:ℝ) ∂oyBrownianLaw)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    · exact Eventually.of_forall fun s ↦ (mF s).aestronglyMeasurable
    · exact Eventually.of_forall fun s ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (hF s ω).1]
        exact (hF s ω).2
    · exact integrable_const _
    · refine ae_of_all _ fun ω ↦ ?_
      let f := oyBrownianLines ω
      have h₀ (j : ℕ) : f j 0 = 0 := twoSidedBrownianPath_zero _
      have h := tendsto_oyEntranceTrianglePairError n f h₀ hε
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      simp only [F,R,oyActualEntranceRows_of_pos n hs]
      rfl
  simpa only [integral_zero] using hT

end HalfSpaceKPZ.Polymer
