import AggarwalHuang.GapObservations
import SixVertexJams.AiryKernel

/-!
# Atomlessness of one-time Airy gaps

The two-point correlation measure assigns zero mass to pairs at any fixed
vertical separation. In particular the adjacent-gap law has null upper
orthant boundaries.
-/

namespace AggarwalHuang

open MeasureTheory Set SixVertexJams.Airy SixVertexJams.LineEnsemble
open scoped ENNReal

private theorem finiteTimeIntensity_pair_separation_eq_zero (T : Finset ℝ) (r : ℝ) :
    ((finiteTimeIntensity T).prod (finiteTimeIntensity T))
      {p | p.1.2 - p.2.2 = r} = 0 := by
  letI : SigmaFinite (finiteTimeIntensity T) := by unfold finiteTimeIntensity; infer_instance
  have hMeas : MeasurableSet {p : (T × ℝ) × (T × ℝ) | p.1.2 - p.2.2 = r} :=
    measurableSet_eq_fun
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
      measurable_const
  rw [Measure.prod_apply hMeas]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with p
  have hSection :
      (Prod.mk p) ⁻¹' {q : (T × ℝ) × (T × ℝ) | q.1.2 - q.2.2 = r} =
        univ ×ˢ {p.2 - r} := by
    ext q
    change p.2 - q.2 = r ↔ True ∧ q.2 = p.2 - r
    constructor
    · intro h
      exact ⟨trivial, by linarith⟩
    · rintro ⟨_, h⟩
      linarith
  rw [hSection]
  simp [finiteTimeIntensity, Measure.prod_prod]

/-- Under the stationary Airy law, any adjacent gap at a fixed time has
no atoms. This is the two-point determinantal intensity applied to pairs
at the specified separation. -/
theorem measure_Airy_adjacentGap_eq_zero {μ : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) (j : ℕ) (t r : ℝ) :
    μ {L | adjacentGap L j t = r} = 0 := by
  classical
  let T : Finset ℝ := {t}
  let t₀ : T := ⟨t, Finset.mem_singleton_self t⟩
  let ν := Measure.pi (fun _ : Fin 2 => finiteTimeIntensity T)
  let B : Set ((T × ℝ) × (T × ℝ)) := {p | p.1.2 - p.2.2 = r}
  let A : Set (Fin 2 → T × ℝ) := {z | (z 0).2 - (z 1).2 = r}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
      measurable_const
  have hA : MeasurableSet A :=
    measurableSet_eq_fun
      ((measurable_snd.comp (measurable_pi_apply 0)).sub
        (measurable_snd.comp (measurable_pi_apply 1))) measurable_const
  have hZero : ν A = 0 := by
    letI : SigmaFinite (finiteTimeIntensity T) := by unfold finiteTimeIntensity; infer_instance
    have hMP := measurePreserving_piFinTwo (fun _ : Fin 2 => finiteTimeIntensity T)
    have hPre : A = MeasurableEquiv.piFinTwo (fun _ : Fin 2 => T × ℝ) ⁻¹' B := rfl
    rw [hPre, ← Measure.map_apply hMP.measurable hB, hMP.map_eq]
    exact finiteTimeIntensity_pair_separation_eq_zero T r
  let f : (Fin 2 → T × ℝ) → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hI : (∫⁻ L, sumDistinctPoints T 2 L f ∂μ) = 0 := by
    rw [(hμ.2.2 T 2).2 f (measurable_const.indicator hA)]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hZero] with z hz
    simp [f, indicator_of_notMem hz]
  let E : Set Ensemble := {L | adjacentGap L j t = r}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun ((measurable_eval j t).sub (measurable_eval (j + 1) t)) measurable_const
  have hLe (L : Ensemble) :
      E.indicator (fun _ => (1 : ℝ≥0∞)) L ≤ sumDistinctPoints T 2 L f := by
    by_cases hL : L ∈ E
    · rw [indicator_of_mem hL, sumDistinctPoints]
      let z : Fin 2 → T × ℕ := ![(t₀, j), (t₀, j + 1)]
      have hz : Function.Injective z := by
        intro i l hil
        fin_cases i <;> fin_cases l <;> simp_all [z]
      have hMem : (fun i : Fin 2 => ((z i).1, L (z i).2 (z i).1.val)) ∈ A := by
        change L j t - L (j + 1) t = r
        exact hL
      exact (show 1 = (if Function.Injective z then
          f (fun i => ((z i).1, L (z i).2 (z i).1.val)) else 0) by
        simp [f, hz, indicator_of_mem hMem]).le.trans (ENNReal.le_tsum (f := fun w : Fin 2 → T × ℕ =>
          if Function.Injective w then f (fun i => ((w i).1, L (w i).2 (w i).1.val)) else 0) z)
    · rw [indicator_of_notMem hL]
      exact zero_le
  have h := lintegral_mono (μ := μ) hLe
  rw [lintegral_indicator hE, setLIntegral_one, hI] at h
  exact le_antisymm h (zero_le)

/-- The coordinates of the Airy gap observation are atomless. -/
theorem gapObservationLaw_Airy_coordinate_eq_zero {μ : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) (t : ℝ) {k : ℕ} (j : Fin k) (r : ℝ) :
    gapObservationLaw μ 1 t k {x | x j = r} = 0 := by
  rw [gapObservationLaw, Measure.map_apply (measurable_gapObservation 1 t k)
    (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)]
  simpa [gapObservation] using measure_Airy_adjacentGap_eq_zero hμ j.val t r

end AggarwalHuang
