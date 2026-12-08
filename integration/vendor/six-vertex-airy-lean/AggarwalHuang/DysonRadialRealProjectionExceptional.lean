import AggarwalHuang.DysonCofinalCapSeparation
import AggarwalHuang.DysonAscentHeightExceptionalSet

/-! # Fixed real coordinates meet either actual radial arm only on a null set -/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_radial_real_projection_meromorphic_countable_and_ae_ne {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (S : ℝ → ℂ) (hS : Continuous S)
    (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot)
    (hRight : Tendsto (fun p => (S p).re) atTop atTop)
    (hab : a ≤ b) (hSide : b < 0 ∨ 0 < a) (c : ℝ) :
    MeromorphicOn (fun p => (S p).re) (uIcc a b) ∧
      ({p ∈ Icc a b | (S p).re = c} : Set ℝ).Countable ∧
      ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a b), (S p).re ≠ c := by
  let f : ℝ → ℝ := fun p => (S p).re
  have hAnalytic (p : ℝ) (hp : p ≠ 0) : AnalyticAt ℝ f p :=
    (Complex.reCLM.analyticAt (S p)).comp
      (analyticAt_dyson_quadratic_phase_lift x ht hv hMass S hS.continuousAt (hUpper p) hp hPhase)
  have hResult (U : Set ℝ) (hMeas : MeasurableSet U) (hConnected : IsPreconnected U)
      (hNZ : ∀ p ∈ U, p ≠ 0) (hSub : Icc a b ⊆ U) (hExists : ∃ p ∈ U, f p ≠ c) :
      MeromorphicOn f (uIcc a b) ∧ ({p ∈ Icc a b | f p = c} : Set ℝ).Countable ∧
        ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a b), f p ≠ c := by
    have hA : AnalyticOnNhd ℝ f U := fun p hp => hAnalytic p (hNZ p hp)
    have hC : AnalyticOnNhd ℝ (fun _ : ℝ => c) U := analyticOnNhd_const
    refine ⟨(hA.mono (by rwa [uIcc_of_le hab])).meromorphicOn,?_⟩
    rcases hA.eqOn_or_eventually_ne_of_preconnected hC hConnected with hEq | hDisc
    · obtain ⟨p,hp,hn⟩ := hExists
      exact (hn (hEq hp)).elim
    · have hDiscrete : DiscreteTopology ({p | f p ≠ c}ᶜ ∩ U : Set ℝ) :=
        isDiscrete_iff_discreteTopology.mp (isDiscrete_of_codiscreteWithin (by
          rw [compl_compl]
          exact hDisc))
      have hCount : ({p | f p ≠ c}ᶜ ∩ U : Set ℝ).Countable :=
        TopologicalSpace.separableSpace_iff_countable.1 inferInstance
      refine ⟨Set.Countable.mono ?_ hCount,
        ae_restrict_of_ae_restrict_of_subset hSub (ae_restrict_le_codiscreteWithin hMeas hDisc)⟩
      intro p hp
      exact ⟨fun hp' => hp' hp.2,hSub hp.1⟩
  rcases hSide with hl | hr
  · apply hResult (Iio 0) measurableSet_Iio isPreconnected_Iio
      (fun p hp => (show p < 0 from hp).ne) (fun p hp => hp.2.trans_lt hl)
    obtain ⟨p,hp,hc⟩ := ((eventually_lt_atBot (0:ℝ)).and (hLeft.eventually (eventually_lt_atBot c))).exists
    exact ⟨p,hp,hc.ne⟩
  · apply hResult (Ioi 0) measurableSet_Ioi isPreconnected_Ioi
      (fun p hp => (show 0 < p from hp).ne') (fun p hp => hr.trans_le hp.1)
    obtain ⟨p,hp,hc⟩ := ((eventually_gt_atTop (0:ℝ)).and (hRight.eventually (eventually_gt_atTop c))).exists
    exact ⟨p,hp,hc.ne'⟩

theorem dyson_radial_real_projection_meromorphic_and_ae_ne {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (S : ℝ → ℂ) (hS : Continuous S)
    (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot)
    (hRight : Tendsto (fun p => (S p).re) atTop atTop)
    (hab : a ≤ b) (hSide : b < 0 ∨ 0 < a) (c : ℝ) :
    MeromorphicOn (fun p => (S p).re) (uIcc a b) ∧
      ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a b), (S p).re ≠ c := by
  obtain ⟨hM,_,hAE⟩ := dyson_radial_real_projection_meromorphic_countable_and_ae_ne
    x ht hv hMass S hS hUpper hPhase hLeft hRight hab hSide c
  exact ⟨hM,hAE⟩

end

end AggarwalHuang
