module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEntranceLink
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Weak continuity of the three-line Whittaker branching kernel -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

private def upperOffset (x : Fin 3 → ℝ) : Fin 3 → ℝ := x-oyRankThreeEntranceTop 1 0

private theorem continuous_upperOffset : Continuous upperOffset := continuous_id.sub continuous_const

private theorem upperOffset_read (x : Fin 3 → ℝ) : oyRankThreeEntranceTop 1 (upperOffset x) = x := by
  funext i
  fin_cases i <;> norm_num [oyRankThreeEntranceTop,upperOffset]

private def branchWeight (x : Fin 3 → ℝ) (p : OYRankThreeHiddenOffsets) :=
  exp (-oyRankThreeEntranceEnergy (upperOffset x) p)

private theorem continuous_branchWeight : Continuous (fun p : (Fin 3 → ℝ) × OYRankThreeHiddenOffsets ↦
    branchWeight p.1 p.2) :=
  continuous_exp.comp ((continuous_oyRankThreeEntranceEnergy.comp
    ((continuous_upperOffset.comp continuous_fst).prodMk continuous_snd)).neg)

private theorem branchWeight_le (x : Fin 3 → ℝ) {η : ℝ} (hη : ‖upperOffset x‖ ≤ η)
    (p : OYRankThreeHiddenOffsets) : branchWeight x p ≤ exp (-exp (-η)*oyRankThreeEntranceEnergy 0 p) := by
  have hh : 0 ≤ η := (norm_nonneg _).trans hη
  have h := (oyRankThreeEntranceEnergy_bounds (upperOffset x) hh
    (fun i ↦ (norm_le_pi_norm (upperOffset x) i).trans hη) p).1
  apply exp_le_exp.mpr
  linarith

private theorem integrable_branchWeight (x : Fin 3 → ℝ) : Integrable (branchWeight x) := by
  apply (integrable_exp_rankThreeEntranceEnergy (exp_pos (-‖upperOffset x‖))).mono'
  · exact (continuous_branchWeight.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun p ↦ by
      have hp : 0 < branchWeight x p := exp_pos _
      rw [Real.norm_eq_abs,abs_of_pos hp]
      exact branchWeight_le x le_rfl p

private theorem branchWeight_measure (x : Fin 3 → ℝ) :
    (oyRankThreeHiddenTriangle x).map (oyRankThreeTriangleOffsets 1) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (branchWeight x p/oyTodaWhittakerGroundState x)) := by
  have h := map_oyRankThreeHiddenTriangle_offsets (t := 1) zero_lt_one (upperOffset x)
  rw [upperOffset_read] at h
  simpa only [branchWeight,div_one] using h

private theorem continuous_integral_branchWeight_mul (f : OYRankThreeHiddenOffsets →ᵇ ℝ) :
    Continuous (fun x ↦ ∫ p, branchWeight x p*f p) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let η := ‖upperOffset x‖+1
  let B (p : OYRankThreeHiddenOffsets) := ‖f‖*exp (-exp (-η)*oyRankThreeEntranceEnergy 0 p)
  have hB : Integrable B := (integrable_exp_rankThreeEntranceEnergy (exp_pos (-η))).const_mul _
  have hNear : ∀ᶠ y in 𝓝 x, ‖upperOffset y‖ ≤ η := by
    have hT : Tendsto (fun y ↦ ‖upperOffset y‖) (𝓝 x) (𝓝 ‖upperOffset x‖) :=
      continuous_upperOffset.norm.continuousAt
    have ht : ∀ᶠ y in 𝓝 x, ‖upperOffset y‖ < η := hT (Iio_mem_nhds (by dsimp [η]; linarith))
    exact ht.mono fun _ h ↦ h.le
  apply tendsto_integral_filter_of_dominated_convergence (μ := volume) B
  · exact Eventually.of_forall fun _ ↦ ((continuous_branchWeight.comp (continuous_const.prodMk continuous_id)).mul
      f.continuous).aestronglyMeasurable
  · filter_upwards [hNear] with y hy
    refine ae_of_all _ fun p ↦ ?_
    have hp : 0 < branchWeight y p := exp_pos _
    rw [norm_mul,Real.norm_eq_abs (branchWeight y p),abs_of_pos hp]
    exact (mul_le_mul (branchWeight_le y hy p) (f.norm_coe_le_norm p) (norm_nonneg _) (exp_pos _).le).trans_eq (mul_comm _ _)
  · exact hB
  · exact ae_of_all _ fun p ↦ ((continuous_branchWeight.comp (continuous_id.prodMk continuous_const)).mul
      continuous_const).continuousAt

private theorem integral_branchWeight_eq (x : Fin 3 → ℝ) :
    ∫ p, branchWeight x p = oyTodaWhittakerGroundState x := by
  let μ := (oyRankThreeHiddenTriangle x).map (oyRankThreeTriangleOffsets 1)
  have mE := (oyRankThreeTriangleOffsets 1).measurable
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).mpr inferInstance
  have hz := oyTodaWhittakerGroundState_pos x
  have h := probReal_univ (μ := μ)
  change ((oyRankThreeHiddenTriangle x).map (oyRankThreeTriangleOffsets 1)).real univ = 1 at h
  have hNonneg (p : OYRankThreeHiddenOffsets) : 0 ≤ branchWeight x p/oyTodaWhittakerGroundState x :=
    div_nonneg (exp_pos _).le hz.le
  rw [Measure.real,branchWeight_measure x,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_branchWeight x).div_const _)
      (ae_of_all _ hNonneg),ENNReal.toReal_ofReal (integral_nonneg hNonneg),integral_div] at h
  simpa only [one_mul] using (div_eq_iff hz.ne').mp h

/-- Integrating a bounded continuous function of the middle row against
its rank-three Whittaker branch gives a continuous function of the upper row. -/
theorem continuous_oyGiventalRankThreeHidden_integral (f : (Fin 2 → ℝ) →ᵇ ℝ) :
    Continuous (fun x : Fin 3 → ℝ ↦ ∫ y, f y ∂oyGiventalRankHiddenKernel 1 x) := by
  let Q (p : OYRankThreeHiddenOffsets) := oyRankThreeEntranceMiddle 1 p
  have cQ : Continuous Q := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : OYRankThreeHiddenOffsets ↦ log 1+p.1)
      fun_prop
    · change Continuous (fun p : OYRankThreeHiddenOffsets ↦ -log 1+p.2.1)
      fun_prop
  let g := f.compContinuous ⟨Q,cQ⟩
  have hFormula (x : Fin 3 → ℝ) : (∫ y, f y ∂oyGiventalRankHiddenKernel 1 x) =
      (∫ p, branchWeight x p*g p)/(∫ p, branchWeight x p) := by
    let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
    let _ := isMarkovKernel_oyGiventalRankHiddenKernel 1
    have hFirst : (oyRankThreeHiddenTriangle x).fst = oyGiventalRankHiddenKernel 1 x := Measure.fst_compProd _ _
    let E := oyRankThreeTriangleOffsets 1
    have hRead : Q ∘ E = (Prod.fst : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → (Fin 2 → ℝ)) := by
      funext p
      exact congrArg Prod.fst ((E.symm_apply_apply p).symm.trans (oyRankThreeTriangleOffsets_symm 1 _)).symm
    have hz := oyTodaWhittakerGroundState_pos x
    have mW : Measurable (fun p ↦ ENNReal.ofReal (branchWeight x p/oyTodaWhittakerGroundState x)) :=
      ((continuous_branchWeight.comp (continuous_const.prodMk continuous_id)).measurable.div_const _).ennreal_ofReal
    rw [← hFirst,Measure.fst]
    have mF : Measurable (fun y : Fin 2 → ℝ ↦ f y) := f.continuous.measurable
    rw [integral_map measurable_fst.aemeasurable mF.aestronglyMeasurable]
    change (∫ p, (f ∘ Prod.fst) p ∂oyRankThreeHiddenTriangle x) = _
    rw [← hRead]
    change (∫ p, g (E p) ∂oyRankThreeHiddenTriangle x) = _
    have mg : Measurable (fun p : OYRankThreeHiddenOffsets ↦ g p) := g.measurable
    have hMap : (∫ p, g p ∂(oyRankThreeHiddenTriangle x).map E) =
        ∫ p, g (E p) ∂oyRankThreeHiddenTriangle x := integral_map E.measurable.aemeasurable mg.aestronglyMeasurable
    rw [← hMap,branchWeight_measure x,
      integral_withDensity_eq_integral_toReal_smul mW (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_branchWeight_eq]
    have hRead' (p : OYRankThreeHiddenOffsets) : (ENNReal.ofReal (branchWeight x p/(∫ p, branchWeight x p))).toReal • g p =
        (branchWeight x p*g p)/(∫ p, branchWeight x p) := by
      have hZ : 0 < ∫ p, branchWeight x p := (integral_branchWeight_eq x).symm ▸ hz
      have hP : 0 ≤ branchWeight x p := (exp_pos _).le
      rw [ENNReal.toReal_ofReal (div_nonneg hP hZ.le),smul_eq_mul]
      ring
    simp_rw [hRead',← integral_div]
  simp_rw [hFormula]
  have hZ : Continuous (fun x ↦ ∫ p, branchWeight x p) := by
    simpa only [BoundedContinuousFunction.const_apply,mul_one] using
      continuous_integral_branchWeight_mul (BoundedContinuousFunction.const _ (1:ℝ))
  exact (continuous_integral_branchWeight_mul g).div hZ (fun x ↦ (integral_branchWeight_eq x).trans_ne
    (oyTodaWhittakerGroundState_pos x).ne')

local instance : IsMarkovKernel (oyGiventalRankHiddenKernel 1) := isMarkovKernel_oyGiventalRankHiddenKernel 1

/-- The normalized middle-row law varies weakly continuously with the upper row. -/
theorem continuous_oyGiventalRankThreeHidden_probability :
    Continuous (fun x : Fin 3 → ℝ ↦ (oyGiventalRankHiddenKernel 1 x).toProbabilityMeasure) :=
  ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr continuous_oyGiventalRankThreeHidden_integral

end HalfSpaceKPZ.Polymer
