module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceCenteredKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Weak continuity of all finite Whittaker branching links -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

private def upperOffset (n : ℕ) (x : Fin (n+1) → ℝ) := x-oyEntranceCenteredRow n 1 0

private theorem upperOffset_read (n : ℕ) (x : Fin (n+1) → ℝ) :
    oyEntranceCenteredRow n 1 (upperOffset n x) = x := by
  funext i
  simp only [oyEntranceCenteredRow,upperOffset,Pi.sub_apply,Pi.zero_apply,add_zero]
  ring

private def branchWeight (n : ℕ) (x : Fin (n+1) → ℝ) (p : OYEntranceTriangle n) :=
  exp (-oyEntranceTriangleEnergy n (upperOffset n x) p)

private theorem continuous_branchWeight (n : ℕ) : Continuous (fun p : (Fin (n+1) → ℝ) × OYEntranceTriangle n ↦
    branchWeight n p.1 p.2) :=
  continuous_exp.comp (((continuous_oyEntranceTriangleEnergy n).comp
    ((continuous_fst.sub continuous_const).prodMk continuous_snd)).neg)

private theorem branchWeight_le (n : ℕ) (x : Fin (n+1) → ℝ) {η : ℝ} (hη : ‖upperOffset n x‖ ≤ η)
    (p : OYEntranceTriangle n) : branchWeight n x p ≤ exp (-exp (-η)*oyEntranceTriangleEnergy n 0 p) := by
  have hh : 0 ≤ η := (norm_nonneg _).trans hη
  have h := (oyEntranceTriangleEnergy_bounds n (upperOffset n x) hh hη p).1
  apply exp_le_exp.mpr
  linarith

private theorem integrable_branchWeight (n : ℕ) (x : Fin (n+1) → ℝ) : Integrable (branchWeight n x) := by
  refine (integrable_exp_oyEntranceTriangleEnergy n (exp_pos (-‖upperOffset n x‖))).mono' ?_ ?_
  · exact ((continuous_branchWeight n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun p ↦ by
      have hp : 0 < branchWeight n x p := exp_pos _
      rw [Real.norm_eq_abs,abs_of_pos hp]
      exact branchWeight_le n x le_rfl p

private theorem move_branchWeight (n : ℕ) (x : Fin (n+1) → ℝ) :
    (oyGiventalTriangleKernel n x).map (oyEntranceTriangleOffsets n 1) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (branchWeight n x p/oyTodaWhittakerGroundState x)) := by
  have h := map_oyGiventalTriangleKernel_offsets n (t := 1) zero_lt_one (upperOffset n x)
  rw [upperOffset_read] at h
  simpa only [branchWeight,div_one] using h

private theorem continuous_integral_branchWeight_mul (n : ℕ) (f : OYEntranceTriangle n →ᵇ ℝ) :
    Continuous (fun x ↦ ∫ p, branchWeight n x p*f p) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let η := ‖upperOffset n x‖+1
  let B (p : OYEntranceTriangle n) := ‖f‖*exp (-exp (-η)*oyEntranceTriangleEnergy n 0 p)
  have hB : Integrable B := (integrable_exp_oyEntranceTriangleEnergy n (exp_pos (-η))).const_mul _
  have hNear : ∀ᶠ y in 𝓝 x, ‖upperOffset n y‖ ≤ η := by
    have hT : Tendsto (fun y ↦ ‖upperOffset n y‖) (𝓝 x) (𝓝 ‖upperOffset n x‖) :=
      (continuous_id.sub continuous_const).norm.continuousAt
    have ht : ∀ᶠ y in 𝓝 x, ‖upperOffset n y‖ < η := hT (Iio_mem_nhds (by dsimp [η]; linarith))
    exact ht.mono fun _ h ↦ h.le
  apply tendsto_integral_filter_of_dominated_convergence (μ := volume) B
  · exact Eventually.of_forall fun _ ↦ (((continuous_branchWeight n).comp (continuous_const.prodMk continuous_id)).mul
      f.continuous).aestronglyMeasurable
  · filter_upwards [hNear] with y hy
    refine ae_of_all _ fun p ↦ ?_
    have hp : 0 < branchWeight n y p := exp_pos _
    rw [norm_mul,Real.norm_eq_abs (branchWeight n y p),abs_of_pos hp]
    exact (mul_le_mul (branchWeight_le n y hy p) (f.norm_coe_le_norm p) (norm_nonneg _) (exp_pos _).le).trans_eq (mul_comm _ _)
  · exact hB
  · exact ae_of_all _ fun p ↦ (((continuous_branchWeight n).comp (continuous_id.prodMk continuous_const)).mul
      continuous_const).continuousAt

private theorem integral_branchWeight_eq (n : ℕ) (x : Fin (n+1) → ℝ) :
    ∫ p, branchWeight n x p = oyTodaWhittakerGroundState x := by
  let μ := (oyGiventalTriangleKernel n x).map (oyEntranceTriangleOffsets n 1)
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (oyEntranceTriangleOffsets n 1).measurable.aemeasurable).mpr inferInstance
  have hz := oyTodaWhittakerGroundState_pos x
  have h := probReal_univ (μ := μ)
  change ((oyGiventalTriangleKernel n x).map (oyEntranceTriangleOffsets n 1)).real univ = 1 at h
  have hNonneg (p : OYEntranceTriangle n) : 0 ≤ branchWeight n x p/oyTodaWhittakerGroundState x :=
    div_nonneg (exp_pos _).le hz.le
  rw [Measure.real,move_branchWeight n x,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_branchWeight n x).div_const _)
      (ae_of_all _ hNonneg),ENNReal.toReal_ofReal (integral_nonneg hNonneg),integral_div] at h
  simpa only [one_mul] using (div_eq_iff hz.ne').mp h

/-- Integrating a bounded continuous function of the immediate lower
row against its Whittaker branching law is continuous in the top row. -/
theorem continuous_oyGiventalRankHidden_integral (n : ℕ) (f : (Fin (n+1) → ℝ) →ᵇ ℝ) :
    Continuous (fun x : Fin (n+2) → ℝ ↦ ∫ y, f y ∂oyGiventalRankHiddenKernel n x) := by
  let Q (p : OYEntranceTriangle (n+1)) := oyEntranceTriangleLast (oyEntranceTriangleBaseline (n+1) 1+p)
  have cQ : Continuous Q := (continuous_oyEntranceTriangleLast n).comp (continuous_const.add continuous_id)
  let g := f.compContinuous ⟨Q,cQ⟩
  have hFormula (x : Fin (n+2) → ℝ) : (∫ y, f y ∂oyGiventalRankHiddenKernel n x) =
      (∫ p, branchWeight (n+1) x p*g p)/(∫ p, branchWeight (n+1) x p) := by
    let K := oyGiventalTriangleKernel (n+1) x
    let E := oyEntranceTriangleOffsets (n+1) 1
    let E' := oyEntranceTriangleSplit n
    let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
    have hFirst : K.map oyEntranceTriangleLast = oyGiventalRankHiddenKernel n x := by
      change K.map (Prod.fst ∘ E') = _
      rw [← Measure.map_map measurable_fst E'.measurable,map_oyGiventalTriangleKernel_split]
      exact Measure.fst_compProd _ _
    have hRead : Q ∘ E = oyEntranceTriangleLast (n := n) := by
      funext p
      have h := oyEntranceTriangleOffsets_symm (n+1) 1 (E p)
      rw [E.symm_apply_apply] at h
      exact congrArg oyEntranceTriangleLast h.symm
    have hz := oyTodaWhittakerGroundState_pos x
    have mW : Measurable (fun p ↦ ENNReal.ofReal (branchWeight (n+1) x p/oyTodaWhittakerGroundState x)) :=
      (((continuous_branchWeight (n+1)).comp (continuous_const.prodMk continuous_id)).measurable.div_const _).ennreal_ofReal
    rw [← hFirst]
    have mF : Measurable (fun y : Fin (n+1) → ℝ ↦ f y) := f.measurable
    rw [integral_map (continuous_oyEntranceTriangleLast n).measurable.aemeasurable mF.aestronglyMeasurable]
    change (∫ p, (f ∘ oyEntranceTriangleLast (n := n)) p ∂K) = _
    rw [← hRead]
    change (∫ p, g (E p) ∂K) = _
    have mg : Measurable (fun p : OYEntranceTriangle (n+1) ↦ g p) := g.measurable
    have hMap : (∫ p, g p ∂K.map E) = ∫ p, g (E p) ∂K :=
      integral_map E.measurable.aemeasurable mg.aestronglyMeasurable
    rw [← hMap,move_branchWeight (n+1) x,
      integral_withDensity_eq_integral_toReal_smul mW (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_branchWeight_eq]
    have hRead' (p : OYEntranceTriangle (n+1)) :
        (ENNReal.ofReal (branchWeight (n+1) x p/(∫ p, branchWeight (n+1) x p))).toReal • g p =
          (branchWeight (n+1) x p*g p)/(∫ p, branchWeight (n+1) x p) := by
      have hZ : 0 < ∫ p, branchWeight (n+1) x p := (integral_branchWeight_eq (n+1) x).symm ▸ hz
      have hP : 0 ≤ branchWeight (n+1) x p := (exp_pos _).le
      rw [ENNReal.toReal_ofReal (div_nonneg hP hZ.le),smul_eq_mul]
      ring
    simp_rw [hRead',← integral_div]
  simp_rw [hFormula]
  have hZ : Continuous (fun x ↦ ∫ p, branchWeight (n+1) x p) := by
    simpa only [BoundedContinuousFunction.const_apply,mul_one] using
      continuous_integral_branchWeight_mul (n+1) (BoundedContinuousFunction.const _ (1:ℝ))
  exact (continuous_integral_branchWeight_mul (n+1) g).div hZ (fun x ↦
    (integral_branchWeight_eq (n+1) x).trans_ne (oyTodaWhittakerGroundState_pos x).ne')

/-- Weak continuity in the conditioning row at arbitrary width. -/
theorem continuous_oyGiventalRankHidden_probability (n : ℕ) :
    let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
    Continuous (fun x : Fin (n+2) → ℝ ↦ (oyGiventalRankHiddenKernel n x).toProbabilityMeasure) := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
  exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr (continuous_oyGiventalRankHidden_integral n)

end HalfSpaceKPZ.Polymer
