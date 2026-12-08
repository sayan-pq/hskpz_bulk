import AggarwalHuang.DysonCappedCombinedCovarianceData
import AggarwalHuang.AffineIntervalProductIntegrabilityInverse

/-! # The actual capped covariance paths transport every genuine physical product -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonCappedCombinedCovarianceData.physical_product_integrable_integral_nine {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (hT : 0 < T) (hUb : ∀ r,0 < (S_b r).im) (hUa : ∀ r,0 < (S_a r).im)
    (K : ℂ → ℂ → ℂ) (e f : Bool) :
    let P := dysonCappedPhysicalPieces S_b hDb hDCb (-T) T (S_b (-T)) (S_b T)
    let Q := dysonCappedPhysicalPieces S_a hDa hDCa (-T) T (S_a (-T)) (S_a T)
    ∀ (_hI : ∀ i j,IntegrableOn (dysonNativeProductKernel
        (if e then (P i).2.2.conjugate else (P i).2.2) (if f then (Q j).2.2.conjugate else (Q j).2.2) K)
        (uIcc (P i).1 (P i).2.1 ×ˢ uIcc (Q j).1 (Q j).2.1) (volume.prod volume)),
    Integrable (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
      (if f then C.second.upper.conjugate else C.second.upper) K)
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod
        (volume.restrict (Ioc (S_a (-T)).re (S_a T).re))) ∧
      (if e then C.first.upper.conjugate else C.first.upper).integral (fun z =>
        (if f then C.second.upper.conjugate else C.second.upper).integral (K z))=
        ∑ i : Fin 3×Fin 3,dysonPhysicalContourProductTerm S_b S_a hDb hDCb hDa hDCa
          (-T) T (-T) T (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) e f K i.1 i.2 := by
  intro P Q hI
  have hUP (i : Fin 3) : EqOn (fun q => (if e then (P i).2.2.conjugate else (P i).2.2).path
      (affineIntervalParameter (P i).1 (P i).2.1
        (threePieceIntervalLower (S_b (-T)).re C.first_core_lower C.first_core_upper i)
        (threePieceIntervalUpper C.first_core_lower C.first_core_upper (S_b T).re i) q))
      (if e then C.first.upper.conjugate else C.first.upper).path
      (Icc (threePieceIntervalLower (S_b (-T)).re C.first_core_lower C.first_core_upper i)
        (threePieceIntervalUpper C.first_core_lower C.first_core_upper (S_b T).re i)) := by
    cases e
    · exact C.first_physical_paths i
    · intro q hq
      exact congrArg conj (C.first_physical_paths i hq)
  have hVQ (i : Fin 3) : EqOn (fun q => (if f then (Q i).2.2.conjugate else (Q i).2.2).path
      (affineIntervalParameter (Q i).1 (Q i).2.1
        (threePieceIntervalLower (S_a (-T)).re C.second_core_lower C.second_core_upper i)
        (threePieceIntervalUpper C.second_core_lower C.second_core_upper (S_a T).re i) q))
      (if f then C.second.upper.conjugate else C.second.upper).path
      (Icc (threePieceIntervalLower (S_a (-T)).re C.second_core_lower C.second_core_upper i)
        (threePieceIntervalUpper C.second_core_lower C.second_core_upper (S_a T).re i)) := by
    cases f
    · exact C.second_physical_paths i
    · intro q hq
      exact congrArg conj (C.second_physical_paths i hq)
  exact dyson_capped_native_integral_eq_nine_physical_pieces
    (if e then C.first.upper.conjugate else C.first.upper) (if f then C.second.upper.conjugate else C.second.upper)
    C.first_splits.1 C.first_splits.2.1 C.first_splits.2.2 C.second_splits.1 C.second_splits.2.1 C.second_splits.2.2
    S_b S_a hDb hDCb hDa hDCa (by linarith only [hT]) (by linarith only [hT])
    (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) (hUb _) (hUb _) (hUa _) (hUa _) e f hUP hVQ K hI

theorem DysonCappedCombinedCovarianceData.radial_real_window {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa) :
    ∀ r ∈ Icc (-T) T,(cL < (S_b r).re ∧ (S_b r).re < cR) ∧
      (cL < (S_a r).re ∧ (S_a r).re < cR) := by
  have hOne {L c d U : ℝ} (Γ : DysonContourArc L U)
      (hLc : L < c) (hcd : c < d) (hdU : d < U) (S : ℝ → ℂ)
      (hPath : ∀ q ∈ Icc c d,S (affineIntervalParameter (-T) T c d q)=Γ.path q)
      (hWindow : ∀ q ∈ Icc L U,cL < (Γ.path q).re ∧ (Γ.path q).re < cR) :
      ∀ r ∈ Icc (-T) T,cL < (S r).re ∧ (S r).re < cR := by
    have hCont : ContinuousOn (affineIntervalParameter (-T) T c d) (Icc c d) := by
      unfold affineIntervalParameter
      fun_prop
    have hImage : Icc (-T) T ⊆ affineIntervalParameter (-T) T c d '' Icc c d := by
      simpa only [affineIntervalParameter_left,affineIntervalParameter_right _ _ _ _ hcd.ne] using
        intermediate_value_Icc hcd.le hCont
    intro r hr
    obtain ⟨q,hq,hqr⟩ := hImage hr
    have h := hWindow q ⟨hLc.le.trans hq.1,hq.2.trans hdU.le⟩
    have hp := hPath q hq
    rw [hqr] at hp
    simpa only [←hp] using h
  exact fun r hr => ⟨hOne C.first.upper C.first_splits.1 C.first_splits.2.1 C.first_splits.2.2 S_b
    (C.first_physical_paths 1) C.first_real_window r hr,
    hOne C.second.upper C.second_splits.1 C.second_splits.2.1 C.second_splits.2.2 S_a
      (C.second_physical_paths 1) C.second_real_window r hr⟩

end
end AggarwalHuang
