module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryClockDilation
public import HalfSpaceKPZ.Polymer.OConnellYorDurationNoise
public import HalfSpaceKPZ.Polymer.OConnellYorMultipathChaosTail

/-! # The exact varying-duration coalescing Wick reduction -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ} {a b : OYParticleConfiguration m}

theorem oyHistoryOccupation_dilation (β : ℝ) (L : ℕ) (p : OYJumpHistory a b)
    {α : ℝ} (hα : 0 < α) (t : ℝ) (u : Fin p.length → ℝ) (z : ℝ × ℝ) :
    oyHistoryOccupation β L p 0 (α*t) (fun i ↦ α*u i) z =
      oyHistoryOccupation β L p 0 t u (z.1,z.2/α) := by
  classical
  unfold oyHistoryOccupation
  rw [oyPathTimes_dilation]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  simp only [Set.indicator_apply,Set.mem_prod,Set.mem_Ioc,lt_div_iff₀ hα,div_le_iff₀ hα]
  simp only [mul_comm α]

/-- The longer clock test equals the short clock test with temperature
multiplied by √α and then pulled back by the physical duration compression. -/
theorem oyRescaledHistoryClockTest_dilation {N : ℕ} (hN : 0 < N)
    (β : ℝ) (L : ℕ) {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    (u : OYHistoryClock a b) (hu : u.2 ∈ oyJumpSimplex u.1.length 0 t) :
    oyRescaledHistoryClockTest N β L 0 (α*t) (oyHistoryClockDilation α u) =
      oyDurationNoisePullback N hα (oyRescaledHistoryClockTest N (β*√α) L 0 t u) := by
  let P := oyDiffusivePoint N
  let Q := oyDurationPoint N α
  have hQ : QuasiMeasurePreserving Q (volume : Measure (ℝ × ℝ)) volume :=
    quasiMeasurePreserving_oyDurationPoint N hα
  have hP : QuasiMeasurePreserving P (volume : Measure (ℝ × ℝ)) volume :=
    ⟨(measurable_oyDiffusivePoint N).aemeasurable,
      (map_volume_oyDiffusivePoint hN).symm ▸ Measure.smul_absolutelyContinuous⟩
  let v (i : Fin u.1.length) := α*u.2 i
  have hv : v ∈ oyJumpSimplex u.1.length 0 (α*t) := by
    change u.2 ∈ (fun w : Fin u.1.length → ℝ ↦ fun i ↦ α*w i) ⁻¹' oyJumpSimplex u.1.length 0 (α*t)
    rw [oyJumpSimplex_preimage_dilation _ hα]
    exact hu
  let F := oyHistoryNoiseTest β (oyJumpHistoryStrips a b L u.1) (oyPathTimes 0 (α*t) v)
  let G := oyHistoryNoiseTest (β*√α) (oyJumpHistoryStrips a b L u.1) (oyPathTimes 0 t u.2)
  have hF := ae_oyHistoryNoiseTest_eq_occupation β L u.1 le_rfl (mul_pos hα ht) hv
  have hG := ae_oyHistoryNoiseTest_eq_occupation (β*√α) L u.1 le_rfl ht hu
  change oyDiffusiveNoisePullback N F = oyDurationNoisePullback N hα (oyDiffusiveNoisePullback N G)
  apply Lp.ext
  filter_upwards [coeFn_oyDiffusiveNoisePullback N F,hP.ae_eq_comp hF,
    coeFn_oyDurationNoisePullback N hα (oyDiffusiveNoisePullback N G),
    hQ.ae_eq_comp (coeFn_oyDiffusiveNoisePullback N G),hQ.ae (hP.ae_eq_comp hG)]
    with z h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply] at h₂ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅,oyHistoryOccupation_dilation β L u.1 hα t u.2 (P z)]
  have hGeom : P (Q z) = ((P z).1,(P z).2/α) := oyDiffusivePoint_oyDurationPoint N hα z
  rw [← hGeom]
  unfold oyHistoryOccupation
  have hR : √α ≠ 0 := (sqrt_pos.mpr hα).ne'
  field_simp [hR]

/-- Exact transport of the normalized rescaled Wick mixture from any positive
duration αt to time t. The clock measure and all particle configurations are
kept on the very same finite bridge. -/
theorem oyRescaledNonintersectingWickPartitionL2_duration_dilation {N : ℕ} (hN : 0 < N)
    (β : ℝ) (L : ℕ) (hL : ∀ j, b.level j ≤ L) (hab : ∀ j, a.level j ≤ b.level j)
    {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    oyRescaledNonintersectingWickPartitionL2 a b N β L 0 (α*t) =
      Lp.compMeasurePreserving (oyDurationNoiseReindex N hα) (measurePreserving_oyDurationNoiseReindex N hα)
        (oyRescaledNonintersectingWickPartitionL2 a b N (β*√α) L 0 t) := by
  let μ := oyHistoryClockLaw a b 0 t
  let ν := oyHistoryClockLaw a b 0 (α*t)
  let C := oyHistoryClockDilation (a := a) (b := b) α
  let he := measurePreserving_oyDurationNoiseReindex N hα
  let Z : Lp ℝ 2 whiteNoiseLaw →L[ℝ] Lp ℝ 2 whiteNoiseLaw :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ he).toContinuousLinearMap
  let F := oyRescaledHistoryClockTest (a := a) (b := b) N (β*√α) L 0 t
  let G := oyRescaledHistoryClockTest (a := a) (b := b) N β L 0 (α*t)
  have hMap : MeasurePreserving C μ ν := measurePreserving_oyHistoryClockLaw_dilation a b hα t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  have hF : StronglyMeasurable F := (continuous_oyRescaledHistoryClockTest hN _ _ _ _).stronglyMeasurable
  have hG : StronglyMeasurable (fun u ↦ whiteNoiseWickExpL2 (G u)) :=
    (continuous_whiteNoiseWickExpL2.comp (continuous_oyRescaledHistoryClockTest hN _ _ _ _)).stronglyMeasurable
  have hI : Integrable (fun u ↦ whiteNoiseWickExpL2 (F u)) μ := by
    apply integrable_whiteNoiseWickExpL2_comp hF
    filter_upwards [ae_oyHistoryClockLaw_mem a b 0 t] with u hu
    exact (norm_oyRescaledHistoryClockTest hN _ L hL le_rfl ht u hu).le
  rw [← integral_oyRescaledHistoryClockWick_eq hN β L hL le_rfl (mul_pos hα ht),
    ← integral_oyRescaledHistoryClockWick_eq hN (β*√α) L hL le_rfl ht]
  change (∫ u,whiteNoiseWickExpL2 (G u) ∂ν) = Z (∫ u,whiteNoiseWickExpL2 (F u) ∂μ)
  rw [← Z.integral_comp_comm hI,← hMap.map_eq,integral_map hMap.measurable.aemeasurable hG.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_oyHistoryClockLaw_mem a b 0 t] with u hu
  change whiteNoiseWickExpL2 (G (C u)) =
    Lp.compMeasurePreserving (oyDurationNoiseReindex N hα) he (whiteNoiseWickExpL2 (F u))
  rw [compMeasurePreserving_oyDurationWickExp]
  exact congrArg whiteNoiseWickExpL2 (oyRescaledHistoryClockTest_dilation hN β L hα ht u hu)

end HalfSpaceKPZ.Polymer
