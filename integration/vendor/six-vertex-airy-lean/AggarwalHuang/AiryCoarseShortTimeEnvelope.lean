import AggarwalHuang.AiryCoarseExteriorEnvelope

/-!
# Coarse Airy reference estimates for all nonnegative time windows

Changing the affine tilt changes the reference parabola by exactly the
same affine function.  Consequently, the normalized reference error is
independent of the duration.  Restricting the envelope at `max(1,T)`
therefore proves the same estimates for `0 ≤ T`, without changing the
existing unit-or-longer-window APIs.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

theorem coarseAffineAiry_reference_error_independent_time {B : ℝ} (hB : 0 < B)
    (S T : ℝ) (L : Ensemble) (j : ℕ) (t : ℝ) :
    coarseAffineAiry B T L j t-coarseAiryReferenceHeight B T j t =
      coarseAffineAiry B S L j t-coarseAiryReferenceHeight B S j t := by
  change coarseAffineAiry B T L j t-
      (-t^2/(Real.sqrt 2*(airyCoarseScale B)^3)+T*t/(Real.sqrt 2*(airyCoarseScale B)^3)-
        ((j:ℝ)+1)^(2/3:ℝ)/B) = _
  rw [coarseAffineAiry_reference_error hB]
  symm
  exact coarseAffineAiry_reference_error hB S L j t

theorem preimage_coarseFiniteAiryEnvelope_mono_duration {B S T : ℝ} (hB : 0 < B)
    (hTS : T ≤ S) (n : ℕ) :
    coarseAffineAiry B S ⁻¹' coarseFiniteAiryEnvelope B S n ⊆
      coarseAffineAiry B T ⁻¹' coarseFiniteAiryEnvelope B T n := by
  intro L hL j hj t ht
  have h := hL j hj t ⟨ht.1,ht.2.trans hTS⟩
  change |coarseAffineAiry B T L j t-coarseAiryReferenceHeight B T j t| ≤ _
  rwa [coarseAffineAiry_reference_error_independent_time hB S T] at *

theorem coarseFiniteAiryEnvelope_compl_measure_le_nonneg_time {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), K ≤ n → ∀ (T : ℝ), 0 ≤ T → T ≤ (n:ℝ)^D →
        (((A : Measure Ensemble).map scaledParabolicAiry).map (coarseAffineAiry B T))
          (coarseFiniteAiryEnvelope B T n)ᶜ ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
  obtain ⟨K,hK,C,c,hC,hc,hTail⟩ := coarseFiniteAiryEnvelope_compl_measure_le hA hG hB hD
  refine ⟨K,hK,C,c,hC,hc,?_⟩
  intro n hn T hT hTn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hS : max 1 T ≤ (n:ℝ)^D := max_le (Real.one_le_rpow hn1 hD) hTn
  have h := hTail n hn (max 1 T) (le_max_left _ _) hS
  rw [Measure.map_apply (measurable_coarseAffineAiry B (max 1 T))
    (isClosed_coarseFiniteAiryEnvelope B (max 1 T) n).measurableSet.compl] at h
  rw [Measure.map_apply (measurable_coarseAffineAiry B T)
    (isClosed_coarseFiniteAiryEnvelope B T n).measurableSet.compl]
  refine (measure_mono ?_).trans h
  intro L hBad hGood
  exact hBad (preimage_coarseFiniteAiryEnvelope_mono_duration hB (le_max_right 1 T) n hGood)

theorem coarseFiniteAiryEnvelope_measure_half_nonneg_time {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ (n : ℕ), K ≤ n → ∀ (T : ℝ), 0 ≤ T → T ≤ (n:ℝ)^D →
      ENNReal.ofReal (1/2:ℝ) ≤
        (((A : Measure Ensemble).map scaledParabolicAiry).map (coarseAffineAiry B T))
          (coarseFiniteAiryEnvelope B T n) := by
  obtain ⟨K,hK,hHalf⟩ := coarseFiniteAiryEnvelope_measure_half hA hG hB hD
  refine ⟨K,hK,?_⟩
  intro n hn T hT hTn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hS : max 1 T ≤ (n:ℝ)^D := max_le (Real.one_le_rpow hn1 hD) hTn
  have h := hHalf n hn (max 1 T) (le_max_left _ _) hS
  rw [Measure.map_apply (measurable_coarseAffineAiry B (max 1 T))
    (isClosed_coarseFiniteAiryEnvelope B (max 1 T) n).measurableSet] at h
  rw [Measure.map_apply (measurable_coarseAffineAiry B T)
    (isClosed_coarseFiniteAiryEnvelope B T n).measurableSet]
  exact h.trans (measure_mono (preimage_coarseFiniteAiryEnvelope_mono_duration hB
    (le_max_right 1 T) n))

theorem coarseReferenceExteriorEvent_measure_half_nonneg_time {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ (m : ℕ), K ≤ m+1 →
      ∀ (T : ℝ), 0 ≤ T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
        ENNReal.ofReal (1/2:ℝ) ≤ (coarseShiftedAiryLaw A B T M (m+1))
          (coarseReferenceExteriorEvent B T M m) := by
  obtain ⟨K,hK,hHalf⟩ := coarseFiniteAiryEnvelope_measure_half_nonneg_time hA hG hB hD
  refine ⟨K,hK,?_⟩
  intro m hm T hT hTn M
  have hDB : MeasurableSet (coarseReferenceExteriorEvent B T M m) :=
    exteriorSigma_le 0 m 0 T _ (measurableSet_coarseReferenceExteriorEvent B T M m)
  rw [coarseShiftedAiryLaw,Measure.map_apply (measurable_affineShift 0 _) hDB]
  exact (hHalf (m+1) hm T hT hTn).trans (measure_mono
    (fun L hL => coarseFiniteAiryEnvelope_shift_mem_exterior hB hT m hL))

theorem coarseShiftedAiryLaw_upperCrossing_le_nonneg_time {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), K ≤ n → ∀ (T : ℝ), 0 ≤ T → T ≤ (n:ℝ)^D → ∀ M : ℝ,
        ∀ j : ℕ, j < 2*n → (coarseShiftedAiryLaw A B T M n)
          (coarseReferenceUpperCrossing B T M n j) ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
  obtain ⟨K,hK,C,c,hC,hc,hTail⟩ := coarseFiniteAiryEnvelope_compl_measure_le_nonneg_time hA hG hB hD
  refine ⟨K,hK,C,c,hC,hc,?_⟩
  intro n hn T hT hTn M j hj
  rw [coarseShiftedAiryLaw,Measure.map_apply (measurable_affineShift 0 _)
    (measurableSet_coarseReferenceUpperCrossing B T M n j)]
  refine (measure_mono (t:=(coarseFiniteAiryEnvelope B T n)ᶜ) ?_).trans (hTail n hn T hT hTn)
  rintro L ⟨t,ht,hCross⟩ hGood
  exact not_lt_of_ge (coarseFiniteAiryEnvelope_shift_bounds hB hGood j hj t ht).2 hCross

end
end AggarwalHuang
