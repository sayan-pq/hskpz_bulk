module

public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingWick
public import HalfSpaceKPZ.Polymer.OrderedOccupationMoments

/-! # A probability measure on the legal histories and their clocks -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ} (a b : OYParticleConfiguration m)

/-- A legal history together with one time coordinate per jump. -/
abbrev OYHistoryClock := Σ p : OYJumpHistory a b, Fin p.length → ℝ

instance oyHistoryClock_opensMeasurableSpace : OpensMeasurableSpace (OYHistoryClock a b) := by
  constructor
  apply MeasurableSpace.generateFrom_le
  intro S hS
  exact MeasurableSpace.measurableSet_iInf.mpr fun p ↦ (isOpen_sigma_iff.mp hS p).measurableSet

theorem measurable_oyHistoryClock_mk (p : OYJumpHistory a b) :
    Measurable (@Sigma.mk (OYJumpHistory a b) (fun p ↦ Fin p.length → ℝ) p) := by
  intro S hS
  exact MeasurableSpace.measurableSet_iInf.mp hS p

/-- Lebesgue measure on each ordered simplex, added over legal histories. -/
@[expose] def oyHistoryClockMeasure (s t : ℝ) : Measure (OYHistoryClock a b) :=
  ∑ p : OYJumpHistory a b, (volume.restrict (oyJumpSimplex p.length s t)).map (Sigma.mk p)

instance isFiniteMeasure_oyHistoryClockMeasure (s t : ℝ) :
    IsFiniteMeasure (oyHistoryClockMeasure a b s t) := by
  let (p : OYJumpHistory a b) : IsFiniteMeasure (volume.restrict (oyJumpSimplex p.length s t)) :=
    isFiniteMeasure_oyJumpSimplex_restrict p.length s t
  unfold oyHistoryClockMeasure
  infer_instance

theorem integral_oyHistoryClockMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s t : ℝ) (F : OYHistoryClock a b → E) (mF : StronglyMeasurable F)
    (hF : ∀ p : OYJumpHistory a b, IntegrableOn (fun u ↦ F ⟨p,u⟩) (oyJumpSimplex p.length s t)) :
    (∫ x, F x ∂oyHistoryClockMeasure a b s t) =
      ∑ p : OYJumpHistory a b, ∫ u in oyJumpSimplex p.length s t, F ⟨p,u⟩ := by
  rw [oyHistoryClockMeasure,integral_finsetSum_measure]
  · exact sum_congr rfl fun p _ ↦
      integral_map (measurable_oyHistoryClock_mk a b p).aemeasurable mF.aestronglyMeasurable
  · intro p _
    exact (integrable_map_measure mF.aestronglyMeasurable
      (measurable_oyHistoryClock_mk a b p).aemeasurable).mpr (hF p)

theorem oyHistoryClockMeasure_real_univ (L : ℕ) {s t : ℝ} (hst : s ≤ t) :
    (oyHistoryClockMeasure a b s t).real univ = oyNonintersectingClockVolume a b L s t := by
  have h := integral_oyHistoryClockMeasure a b s t (fun _ ↦ (1:ℝ)) stronglyMeasurable_const
    (fun p ↦ by
      let := isFiniteMeasure_oyJumpSimplex_restrict p.length s t
      exact integrable_const _)
  rw [integral_const,smul_eq_mul,mul_one] at h
  rw [h,oyNonintersectingClockVolume,oyNonintersectingLinePartition_eq_sum_history _ _ _ _ _ hst]
  simp only [oyJumpHistoryPartition,oyJumpHistoryWeight,zero_mul,Real.exp_zero]

/-- Normalized law of the actual clocks and histories. -/
@[expose] def oyHistoryClockLaw (s t : ℝ) : Measure (OYHistoryClock a b) :=
  (oyHistoryClockMeasure a b s t univ)⁻¹ • oyHistoryClockMeasure a b s t

theorem isProbabilityMeasure_oyHistoryClockLaw {s t : ℝ} (hst : s < t)
    (hab : ∀ i, a.level i ≤ b.level i) : IsProbabilityMeasure (oyHistoryClockLaw a b s t) := by
  have hV : 0 < oyNonintersectingClockVolume a b 0 s t := by
    rw [oyNonintersectingClockVolume_eq_poisson a b 0 hst.le]
    exact mul_pos (Real.exp_pos _) ((oyPoissonNonintersectingTransition_pos_iff
      (by norm_num : (0:ℝ≥0) < 1) hst a b).mpr hab)
  have h0 : oyHistoryClockMeasure a b s t univ ≠ 0 := by
    rw [← measureReal_ne_zero_iff,oyHistoryClockMeasure_real_univ a b 0 hst.le]
    exact hV.ne'
  constructor
  rw [oyHistoryClockLaw,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]

theorem integral_oyHistoryClockLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ) {s t : ℝ} (hst : s ≤ t) (F : OYHistoryClock a b → E) (mF : StronglyMeasurable F)
    (hF : ∀ p : OYJumpHistory a b, IntegrableOn (fun u ↦ F ⟨p,u⟩) (oyJumpSimplex p.length s t)) :
    (∫ x, F x ∂oyHistoryClockLaw a b s t) =
      (oyNonintersectingClockVolume a b L s t)⁻¹ •
        ∑ p : OYJumpHistory a b, ∫ u in oyJumpSimplex p.length s t, F ⟨p,u⟩ := by
  rw [oyHistoryClockLaw,integral_smul_measure,ENNReal.toReal_inv,← measureReal_def,
    oyHistoryClockMeasure_real_univ a b L hst,integral_oyHistoryClockMeasure a b s t F mF hF]

/-- The clocks under the normalized measure belong to their legal simplices. -/
theorem ae_oyHistoryClockLaw_mem (s t : ℝ) :
    ∀ᵐ x ∂oyHistoryClockLaw a b s t, x.2 ∈ oyJumpSimplex x.1.length s t := by
  apply Measure.ae_smul_measure (μ := oyHistoryClockMeasure a b s t)
  unfold oyHistoryClockMeasure
  rw [ae_finsetSum_measure_iff]
  intro p _
  have hM : MeasurableSet {x : OYHistoryClock a b | x.2 ∈ oyJumpSimplex x.1.length s t} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    exact (isOpen_oyJumpSimplex j.length s t).measurableSet
  exact (ae_map_iff (measurable_oyHistoryClock_mk a b p).aemeasurable hM).mpr
    (ae_restrict_mem (isOpen_oyJumpSimplex p.length s t).measurableSet)

end HalfSpaceKPZ.Polymer
