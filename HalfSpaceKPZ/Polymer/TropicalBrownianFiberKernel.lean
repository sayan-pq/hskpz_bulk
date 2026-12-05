module

public import HalfSpaceKPZ.Polymer.TropicalBrownianTerminalFiber
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.WithDensity

/-! # The measurable uniform kernel on real terminal interlacing fibers -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

theorem measurableSet_tropicalStrictRows (m : ℕ) :
    MeasurableSet {y : Fin m → ℝ | StrictMono y} := by
  have he : {y : Fin m → ℝ | StrictMono y} =
      ⋂ i : Fin m, ⋂ j : Fin m, {y | i < j → y i < y j} := by
    ext y
    simp only [mem_ofPred_eq,mem_iInter,StrictMono]
  rw [he]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i < j
  · simpa only [hij,true_implies] using (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
  · simp [hij]

theorem measurable_tropicalHiddenFiber_volume (m : ℕ) :
    Measurable (fun y : Fin m → ℝ ↦ volume (tropicalHiddenFiber (fun i ↦ y i.rev))) := by
  let Y := Fin m → ℝ
  let Z := TropicalHiddenIndex m → ℝ
  let S : Set (Y × Z) := {z | z.2 ∈ tropicalHiddenFiber (fun i ↦ z.1 i.rev)}
  have hS : MeasurableSet S := ((isClosed_tropicalHiddenInterlaces_joint m).preimage
    ((continuous_pi fun i ↦ (continuous_apply i.rev).comp continuous_fst).prodMk continuous_snd)).measurableSet
  have hg : Measurable (S.indicator (fun _ ↦ (1:ℝ≥0∞))) := measurable_const.indicator hS
  have he : (fun y : Y ↦ ∫⁻ z, S.indicator (fun _ ↦ (1:ℝ≥0∞)) (y,z) ∂(volume : Measure Z)) =
      (fun y ↦ volume (tropicalHiddenFiber (fun i ↦ y i.rev))) := by
    funext y
    change (∫⁻ z, (tropicalHiddenFiber (fun i ↦ y i.rev)).indicator (fun _ ↦ (1:ℝ≥0∞)) z) = _
    rw [lintegral_indicator_const (isClosed_tropicalHiddenFiber _).measurableSet,one_mul]
  rw [← he]
  exact hg.lintegral_prod_right'

theorem volume_tropicalHiddenFiber_rev_ne_top {m : ℕ} (y : Fin m → ℝ) :
    volume (tropicalHiddenFiber (fun i ↦ y i.rev)) ≠ ⊤ := by
  let D : Set (TropicalHiddenIndex m → ℝ) := univ.pi (fun _ ↦ Icc (-‖y‖) ‖y‖)
  have hDc : IsCompact D := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSub : tropicalHiddenFiber (fun i ↦ y i.rev) ⊆ D :=
    tropicalHiddenFiber_subset_box fun i ↦ abs_le.mp (norm_le_pi_norm y i.rev)
  exact ((measure_mono hSub).trans_lt hDc.measure_lt_top).ne

/-- Normalized Lebesgue measure on the interlacing fiber at strict visible
rows, with a point mass elsewhere to define a Markov kernel. -/
@[expose] def tropicalBrownianTerminalFiberKernel (m : ℕ) :
    Kernel (Fin m → ℝ) (TropicalHiddenIndex m → ℝ) :=
  Kernel.piecewise (measurableSet_tropicalStrictRows m)
    ((Kernel.const _ volume).withDensity fun y z ↦
      (tropicalHiddenFiber (fun i ↦ y i.rev)).indicator
        (fun _ ↦ (volume (tropicalHiddenFiber (fun i ↦ y i.rev)))⁻¹) z)
    (Kernel.deterministic (fun _ ↦ 0) measurable_const)

theorem tropicalBrownianTerminalFiberKernel_apply {m : ℕ} {y : Fin m → ℝ} (hy : StrictMono y) :
    tropicalBrownianTerminalFiberKernel m y =
      (volume (tropicalHiddenFiber (fun i ↦ y i.rev)))⁻¹ •
        volume.restrict (tropicalHiddenFiber (fun i ↦ y i.rev)) := by
  let S : Set ((Fin m → ℝ) × (TropicalHiddenIndex m → ℝ)) :=
    {z | z.2 ∈ tropicalHiddenFiber (fun i ↦ z.1 i.rev)}
  have hS : MeasurableSet S := ((isClosed_tropicalHiddenInterlaces_joint m).preimage
    ((continuous_pi fun i ↦ (continuous_apply i.rev).comp continuous_fst).prodMk continuous_snd)).measurableSet
  have meas : Measurable (fun p : (Fin m → ℝ) × (TropicalHiddenIndex m → ℝ) ↦
      (tropicalHiddenFiber (fun i ↦ p.1 i.rev)).indicator
        (fun _ ↦ (volume (tropicalHiddenFiber (fun i ↦ p.1 i.rev)))⁻¹) p.2) :=
    (((measurable_tropicalHiddenFiber_volume m).comp measurable_fst).inv).indicator hS
  rw [tropicalBrownianTerminalFiberKernel,Kernel.piecewise_apply,
    ite_eq_left (show y ∈ {y : Fin m → ℝ | StrictMono y} from hy),
    Kernel.withDensity_apply _ meas,Kernel.const_apply,
    withDensity_indicator (isClosed_tropicalHiddenFiber _).measurableSet,withDensity_const]

instance (m : ℕ) : IsMarkovKernel (tropicalBrownianTerminalFiberKernel m) := by
  constructor
  intro y
  constructor
  by_cases hy : StrictMono y
  · have hAnti : StrictAnti (fun i : Fin m ↦ y i.rev) :=
      fun _ _ hij ↦ hy (Fin.rev_lt_rev.mpr hij)
    rw [tropicalBrownianTerminalFiberKernel_apply hy,smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ,ENNReal.inv_mul_cancel (volume_tropicalHiddenFiber_pos hAnti).ne'
      (volume_tropicalHiddenFiber_rev_ne_top y)]
  · rw [tropicalBrownianTerminalFiberKernel,Kernel.piecewise_apply,
      ite_eq_right (show y ∉ {y : Fin m → ℝ | StrictMono y} from hy),Kernel.deterministic_apply]
    exact Measure.dirac_apply_of_mem (mem_univ _)

theorem integral_tropicalBrownianTerminalFiberKernel {m : ℕ} {y : Fin m → ℝ}
    (hy : StrictMono y) (F : (TropicalHiddenIndex m → ℝ) → ℝ) :
    (∫ z, F z ∂tropicalBrownianTerminalFiberKernel m y) =
      tropicalBrownianTerminalFiberMean F y := by
  rw [tropicalBrownianTerminalFiberKernel_apply hy,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,tropicalBrownianTerminalFiberMean,div_eq_mul_inv,mul_comm]
  rfl

end HalfSpaceKPZ.Polymer
