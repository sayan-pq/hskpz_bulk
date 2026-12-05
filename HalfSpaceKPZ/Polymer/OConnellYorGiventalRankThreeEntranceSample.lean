module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEntranceInitialCoupling
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridStep
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Coupling the actual near-zero rows with fresh Whittaker samples -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

abbrev OYRankThreeInitialSamples := (Fin 1 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ)

/-- The auxiliary draws used to couple the actual middle row to the
normalized Whittaker branching sample of the same upper row. -/
@[expose] def oyRankThreeInitialKernel : Kernel (OYGiventalRows 1) OYRankThreeInitialSamples :=
  ((oyGiventalRankHiddenKernel 0).comap Prod.snd measurable_snd).prod
    (((oyGiventalRankHiddenKernel 1).compProd
      ((oyGiventalRankHiddenKernel 0).comap Prod.snd measurable_snd)).comap Prod.fst measurable_fst)

instance isMarkovKernel_oyRankThreeInitialKernel : IsMarkovKernel oyRankThreeInitialKernel := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 1
  unfold oyRankThreeInitialKernel
  infer_instance

theorem oyRankThreeInitialKernel_apply (p : OYGiventalRows 1) :
    oyRankThreeInitialKernel p = oyRankThreeInitialCoupling p.1 p.2 := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 1
  unfold oyRankThreeInitialKernel
  rw [Kernel.prod_apply,Kernel.comap_apply,Kernel.comap_apply,Kernel.compProd_apply_eq_compProd_sectR]
  congr 1

@[expose] def oyRankThreeActualInitialRows (t : ℝ) (ω : OYBrownianSample) : OYGiventalRows 1 :=
  if 0 < t then (oyGiventalObservedUpper 1 t ω,oyGiventalObservedLower 1 t ω) else 0

theorem oyRankThreeActualInitialRows_of_pos {t : ℝ} (ht : 0 < t) (ω : OYBrownianSample) :
    oyRankThreeActualInitialRows t ω = (oyGiventalObservedUpper 1 t ω,oyGiventalObservedLower 1 t ω) :=
  ite_eq_left ht

theorem measurable_oyRankThreeActualInitialRows (t : ℝ) : Measurable (oyRankThreeActualInitialRows t) := by
  by_cases ht : 0 < t
  · have he : oyRankThreeActualInitialRows t =
        fun ω ↦ (oyGiventalObservedUpper 1 t ω,oyGiventalObservedLower 1 t ω) := by
      funext ω
      simp only [oyRankThreeActualInitialRows,ite_eq_left ht]
    rw [he]
    exact (measurable_oyGiventalObservedUpper 1 ht).prodMk (measurable_oyGiventalObservedLower 1 ht)
  · have he : oyRankThreeActualInitialRows t = fun _ ↦ 0 := by
      funext ω
      simp only [oyRankThreeActualInitialRows,ite_eq_right ht]
    rw [he]
    exact measurable_const

/-- Extend the actual sampled environment with both auxiliary branching
samples at a given observation time. -/
@[expose] def oyRankThreeActualInitialCoupling (t : ℝ) : Measure (OYBrownianSample × OYRankThreeInitialSamples) :=
  oyBrownianLaw.compProd (oyRankThreeInitialKernel.comap (oyRankThreeActualInitialRows t)
    (measurable_oyRankThreeActualInitialRows t))

/-- Discrepancy between the incoming actual and sampled hidden rows. -/
@[expose] def oyRankThreeInitialDiscrepancy (t : ℝ) (p : OYBrownianSample × OYRankThreeInitialSamples) : ℝ :=
  ‖(oyRankThreeActualInitialRows t p.1).2-p.2.2.1‖+|p.2.1 0-p.2.2.2 0|

theorem measurable_oyRankThreeInitialDiscrepancy (t : ℝ) : Measurable (oyRankThreeInitialDiscrepancy t) := by
  have mY := (measurable_oyRankThreeActualInitialRows t).comp (measurable_fst :
    Measurable (Prod.fst : OYBrownianSample × OYRankThreeInitialSamples → OYBrownianSample))
  unfold oyRankThreeInitialDiscrepancy
  exact (mY.snd.sub measurable_snd.snd.fst).norm.add
    ((continuous_abs : Continuous (fun q : ℝ ↦ |q|)).measurable.comp
      (((measurable_pi_apply 0).comp measurable_snd.fst).sub
        ((measurable_pi_apply 0).comp measurable_snd.snd.snd)))

/-- Under the genuine Brownian ensemble law, the incoming actual and
independently branched hidden rows become arbitrarily close at small
time. The probability uses the coupled initial law at that time. -/
theorem tendsto_oyRankThreeActualInitialCoupling_discrepancy (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun t ↦ (oyRankThreeActualInitialCoupling t).real
      {p | ε ≤ oyRankThreeInitialDiscrepancy t p}) (𝓝[>] 0) (𝓝 0) := by
  let A (t : ℝ) : Set (OYBrownianSample × OYRankThreeInitialSamples) :=
    {p | ε ≤ oyRankThreeInitialDiscrepancy t p}
  let K (t : ℝ) := oyRankThreeInitialKernel.comap (oyRankThreeActualInitialRows t)
    (measurable_oyRankThreeActualInitialRows t)
  let F (t : ℝ) (ω : OYBrownianSample) := (K t ω).real (Prod.mk ω ⁻¹' A t)
  have mA (t : ℝ) : MeasurableSet (A t) := measurableSet_le measurable_const (measurable_oyRankThreeInitialDiscrepancy t)
  have mF (t : ℝ) : Measurable (F t) :=
    (Kernel.measurable_kernel_prodMk_left (κ := K t) (mA t)).ennreal_toReal
  have hF (t : ℝ) (ω : OYBrownianSample) : F t ω ∈ Icc 0 1 := ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩
  have hi (t : ℝ) : Integrable (F t) oyBrownianLaw := Integrable.of_bound (mF t).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (hF t ω).1]; exact (hF t ω).2)
  have hEq (t : ℝ) : (oyRankThreeActualInitialCoupling t).real (A t) = ∫ ω, F t ω ∂oyBrownianLaw := by
    change (oyBrownianLaw.compProd (K t)).real (A t) = _
    have hENN (ω : OYBrownianSample) : ENNReal.ofReal (F t ω) = K t ω (Prod.mk ω ⁻¹' A t) :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [Measure.real,Measure.compProd_apply (mA t)]
    simp_rw [← hENN, ← ofReal_integral_eq_lintegral_ofReal (hi t) (ae_of_all _ fun ω ↦ (hF t ω).1),
      ENNReal.toReal_ofReal (integral_nonneg (fun ω ↦ (hF t ω).1))]
  change Tendsto (fun t ↦ (oyRankThreeActualInitialCoupling t).real (A t)) (𝓝[>] 0) (𝓝 0)
  simp_rw [hEq]
  have hZero : (∫ _ : OYBrownianSample, (0:ℝ) ∂oyBrownianLaw) = 0 := integral_zero _ _
  have hT : Tendsto (fun t ↦ ∫ ω, F t ω ∂oyBrownianLaw) (𝓝[>] 0)
      (𝓝 (∫ _ : OYBrownianSample, (0:ℝ) ∂oyBrownianLaw)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    · exact Eventually.of_forall fun t ↦ (mF t).aestronglyMeasurable
    · exact Eventually.of_forall fun t ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (hF t ω).1]
        exact (hF t ω).2
    · exact integrable_const _
    · refine ae_of_all _ fun ω ↦ ?_
      let f := oyBrownianLines ω
      have h₀ (j : ℕ) : f j 0 = 0 := twoSidedBrownianPath_zero _
      have h := tendsto_oyRankThreeInitialCoupling_discrepancy f h₀ ε hε
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      have hK : K t ω = oyRankThreeInitialCoupling (oyGiventalObservedUpper 1 t ω) (oyGiventalObservedLower 1 t ω) := by
        rw [show K t ω = oyRankThreeInitialKernel (oyRankThreeActualInitialRows t ω) from Kernel.comap_apply _ _ _,
          oyRankThreeInitialKernel_apply,oyRankThreeActualInitialRows_of_pos ht]
      have hA : Prod.mk ω ⁻¹' A t = {p : OYRankThreeInitialSamples |
          ε ≤ ‖oyGiventalObservedLower 1 t ω-p.2.1‖+|p.1 0-p.2.2 0|} := by
        ext p
        change ε ≤ ‖(oyRankThreeActualInitialRows t ω).2-p.2.1‖+|p.1 0-p.2.2 0| ↔ _
        rw [oyRankThreeActualInitialRows_of_pos ht]
        rfl
      simp only [F,hK,hA,f]
      rfl
  simpa only [hZero] using hT

end HalfSpaceKPZ.Polymer
