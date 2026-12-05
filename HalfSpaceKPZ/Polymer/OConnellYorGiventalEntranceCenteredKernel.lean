module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceTriangleKernel

/-! # Concentration of the normalized Whittaker triangle around its entrance centers -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Finite entrance centers of every hidden row. -/
@[expose] def oyEntranceTriangleBaseline (n : ℕ) (t : ℝ) : OYEntranceTriangle n :=
  fun j ↦ oyEntranceCenteredRow j.val t 0

/-- Translate a Whittaker triangle into its entrance-offset coordinates. -/
@[expose] def oyEntranceTriangleOffsets (n : ℕ) (t : ℝ) : OYEntranceTriangle n ≃ᵐ OYEntranceTriangle n :=
  MeasurableEquiv.addLeft (-oyEntranceTriangleBaseline n t)

theorem oyEntranceTriangleOffsets_symm (n : ℕ) (t : ℝ) (p : OYEntranceTriangle n) :
    (oyEntranceTriangleOffsets n t).symm p = oyEntranceTriangleBaseline n t+p := by
  apply (oyEntranceTriangleOffsets n t).injective
  rw [MeasurableEquiv.apply_symm_apply]
  change p = -oyEntranceTriangleBaseline n t+(oyEntranceTriangleBaseline n t+p)
  abel

private theorem oyEntranceTriangleEnergy_eq_givental (n : ℕ) {t : ℝ} (ht : 0 < t)
    (δ : Fin (n+1) → ℝ) (p : OYEntranceTriangle n) :
    t*oyGiventalTriangleEnergy n (oyEntranceCenteredRow n t δ) (oyEntranceTriangleBaseline n t+p) =
      oyEntranceTriangleEnergy n δ p := by
  induction n with
  | zero => exact mul_zero _
  | succ n ih =>
      let y := oyEntranceTriangleLast p
      let q := oyEntranceTrianglePrefix p
      have hy : oyEntranceTriangleLast (oyEntranceTriangleBaseline (n+1) t+p) = oyEntranceCenteredRow n t y :=
        funext fun i ↦ by
          change oyEntranceCenteredRow n t 0 i+y i = oyEntranceCenteredRow n t y i
          simp only [oyEntranceCenteredRow,Pi.zero_apply,add_zero]
      have hq : oyEntranceTrianglePrefix (oyEntranceTriangleBaseline (n+1) t+p) =
          oyEntranceTriangleBaseline n t+q := rfl
      change t*(whittakerGiventalLogEnergy (oyEntranceCenteredRow (n+1) t δ)
          (oyEntranceTriangleLast (oyEntranceTriangleBaseline (n+1) t+p))+
        oyGiventalTriangleEnergy n (oyEntranceTriangleLast (oyEntranceTriangleBaseline (n+1) t+p))
          (oyEntranceTrianglePrefix (oyEntranceTriangleBaseline (n+1) t+p))) =
        oyEntranceRankEnergy n δ y+oyEntranceTriangleEnergy n y q
      rw [hy,hq,mul_add,oyEntranceRankEnergy_eq_whittaker n ht,ih y q]

/-- The actual normalized Whittaker triangle has the entrance energy
divided by time after subtracting the factorial entrance centers. -/
theorem map_oyGiventalTriangleKernel_offsets (n : ℕ) {t : ℝ} (ht : 0 < t) (δ : Fin (n+1) → ℝ) :
    (oyGiventalTriangleKernel n (oyEntranceCenteredRow n t δ)).map (oyEntranceTriangleOffsets n t) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (exp (-(oyEntranceTriangleEnergy n δ p)/t)/
        oyTodaWhittakerGroundState (oyEntranceCenteredRow n t δ))) := by
  let x := oyEntranceCenteredRow n t δ
  let E := oyEntranceTriangleOffsets n t
  let w (p : OYEntranceTriangle n) := ENNReal.ofReal
    (exp (-oyGiventalTriangleEnergy n x p)/oyTodaWhittakerGroundState x)
  have mW : Measurable w := ((continuous_exp.comp ((continuous_oyGiventalTriangleEnergy n).comp
    (continuous_const.prodMk continuous_id)).neg).measurable.div_const _).ennreal_ofReal
  have hMP : MeasurePreserving E volume volume := measurePreserving_add_left _ _
  change (oyGiventalTriangleKernel n x).map E = _
  rw [oyGiventalTriangleKernel_apply,map_withDensity_eq_of_measurePreserving_equiv E _ _ hMP _ mW]
  congr 1
  funext p
  have h := oyEntranceTriangleEnergy_eq_givental n ht δ p
  change t*oyGiventalTriangleEnergy n x (oyEntranceTriangleBaseline n t+p) = _ at h
  change ENNReal.ofReal (exp (-oyGiventalTriangleEnergy n x (E.symm p))/oyTodaWhittakerGroundState x) = _
  rw [oyEntranceTriangleOffsets_symm]
  congr 3
  rw [← h]
  field_simp

/-- The centered Whittaker triangle concentrates near the origin
whenever the top-row perturbation tends to zero. -/
theorem tendsto_oyGiventalTriangleKernel_offsets_tail (n : ℕ) {δ : ℝ → Fin (n+1) → ℝ}
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ ((oyGiventalTriangleKernel n (oyEntranceCenteredRow n t (δ t))).map
      (oyEntranceTriangleOffsets n t)).real {p | ε ≤ ‖p‖}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨η,C,c,hη,_,hc,hBound⟩ := exists_oyEntranceTriangleLaplaceBound n hε
  have hNear : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖δ t‖ ≤ η := by
    have h := hδ.norm
    rw [norm_zero] at h
    exact (h.eventually_lt_const hη).mono fun _ hh ↦ hh.le
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) (Iio_mem_nhds zero_lt_one)] with t h₀ h₁
    exact ⟨h₀,h₁⟩
  have hDecay : Tendsto (fun t : ℝ ↦ C*exp (-c/t)) (𝓝[>] 0) (𝓝 0) := by
    have hNeg : Tendsto (fun t : ℝ ↦ -c/t) (𝓝[>] 0) atBot := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    simpa only [Function.comp_apply,mul_zero] using tendsto_const_nhds.mul (tendsto_exp_atBot.comp hNeg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDecay
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [ht,hNear] with t hT hclose
  let x := oyEntranceCenteredRow n t (δ t)
  let E := oyEntranceTriangleOffsets n t
  let W (p : OYEntranceTriangle n) := exp (-(oyEntranceTriangleEnergy n (δ t) p)/t)
  let B : Set (OYEntranceTriangle n) := {p | ε ≤ ‖p‖}
  let ρ := (oyGiventalTriangleKernel n x).map E
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).mpr inferInstance
  have hρ : ρ = volume.withDensity (fun p ↦ ENNReal.ofReal (W p/oyTodaWhittakerGroundState x)) :=
    map_oyGiventalTriangleKernel_offsets n hT.1 (δ t)
  obtain ⟨hI,hW,hBound⟩ := hBound t hT (δ t) hclose
  have hz := oyTodaWhittakerGroundState_pos x
  have hNonneg (p) : 0 ≤ W p/oyTodaWhittakerGroundState x := div_nonneg (exp_pos _).le hz.le
  have hNorm : (∫ p, W p) = oyTodaWhittakerGroundState x := by
    have hM := probReal_univ (μ := ρ)
    rw [Measure.real,hρ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hI.div_const _) (ae_of_all _ hNonneg),
      ENNReal.toReal_ofReal (integral_nonneg hNonneg),integral_div] at hM
    simpa only [one_mul] using (div_eq_iff hz.ne').mp hM
  have mB : MeasurableSet B := measurableSet_le measurable_const continuous_norm.measurable
  change ρ.real B ≤ _
  rw [Measure.real,hρ,withDensity_apply _ mB,← ofReal_integral_eq_lintegral_ofReal
    ((hI.div_const _).integrableOn) (ae_of_all _ hNonneg),
    ENNReal.toReal_ofReal (integral_nonneg hNonneg),integral_div,← hNorm]
  exact hBound

end HalfSpaceKPZ.Polymer
