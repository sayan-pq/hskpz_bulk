import AHPortCompat
import AggarwalHuang.AiryCoarseFiniteRankEnvelope
import AggarwalHuang.RecenteringOnScale

/-!
# A good exterior for the actual shifted coarse Airy reference

Only the two endpoint vectors and the lower neighboring curve enter
the exterior event.  The finite-rank Airy envelope puts this event at
probability at least one half and controls each upper crossing under
the same actual reference law.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

def coarseShiftedAiryLaw (A : ProbabilityMeasure Ensemble) (B T M : ℝ) (n : ℕ) : Measure Ensemble :=
  (((A : Measure Ensemble).map scaledParabolicAiry).map (coarseAffineAiry B T)).map
    (affineShift 0 (M+(Real.log n)^2))

instance coarseShiftedAiryLaw_isProbability (A : ProbabilityMeasure Ensemble)
    (B T M : ℝ) (n : ℕ) : IsProbabilityMeasure (coarseShiftedAiryLaw A B T M n) := by
  haveI : IsProbabilityMeasure ((A : Measure Ensemble).map scaledParabolicAiry) :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  haveI : IsProbabilityMeasure (((A : Measure Ensemble).map scaledParabolicAiry).map (coarseAffineAiry B T)) :=
    Measure.isProbabilityMeasure_map (measurable_coarseAffineAiry B T).aemeasurable
  exact Measure.isProbabilityMeasure_map (measurable_affineShift 0 _).aemeasurable

theorem hasBrownianGibbs_coarseShiftedAiryLaw {A : ProbabilityMeasure Ensemble}
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B : ℝ} (hB : 0 < B) (T M : ℝ) (n : ℕ) :
    HasBrownianGibbs 1 (coarseShiftedAiryLaw A B T M n) :=
  (HasBrownianGibbs.coarseAffineAiry hG hB T).add_affine 0 _

def coarseReferenceExteriorEvent (B T M : ℝ) (m : ℕ) : Set Ensemble :=
  {L | (∀ i : Fin (m+1),
      M-((i.val:ℝ)+1)^(2/3:ℝ)/B ≤ L i.val 0 ∧
      M-((i.val:ℝ)+1)^(2/3:ℝ)/B ≤ L i.val T) ∧
    ∀ t ∈ Icc 0 T, M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B ≤ L (m+1) t}

theorem measurableSet_coarseReferenceExteriorEvent (B T M : ℝ) (m : ℕ) :
    MeasurableSet[exteriorSigma 0 m 0 T] (coarseReferenceExteriorEvent B T M m) := by
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m 0 T
  have hEnd : MeasurableSet {L : Ensemble | ∀ i : Fin (m+1),
      M-((i.val:ℝ)+1)^(2/3:ℝ)/B ≤ L i.val 0 ∧
      M-((i.val:ℝ)+1)^(2/3:ℝ)/B ≤ L i.val T} := by
    have hEq : {L : Ensemble | ∀ i : Fin (m+1),
        M-((i.val:ℝ)+1)^(2/3:ℝ)/B ≤ L i.val 0 ∧
        M-((i.val:ℝ)+1)^(2/3:ℝ)/B ≤ L i.val T} =
      ⋂ i : Fin (m+1), {L : Ensemble |
        M-((i.val:ℝ)+1)^(2/3:ℝ)/B ≤ L i.val 0 ∧
        M-((i.val:ℝ)+1)^(2/3:ℝ)/B ≤ L i.val T} := by ext L; simp
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const (measurable_eval_exterior 0 m i.val 0 T 0 (by simp))).inter
        (measurableSet_le measurable_const (measurable_eval_exterior 0 m i.val 0 T T (by simp)))
  let F (L : Ensemble) (t : ℝ) := M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B-L (m+1) t
  have hFloor : MeasurableSet {L : Ensemble | ∀ t ∈ Icc 0 T,
      M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B ≤ L (m+1) t} := by
    have hEq : {L : Ensemble | ∀ t ∈ Icc 0 T,
        M-(((m+1:ℕ):ℝ)+1)^(2/3:ℝ)/B ≤ L (m+1) t} =
      {L : Ensemble | ∀ t ∈ Icc 0 T, F L t ≤ 0} := by
      ext L
      simp only [mem_setOf_eq,F,sub_nonpos]
    rw [hEq]
    exact measurableSet_forall_continuous_nonpos_on (Icc 0 T) F
      (fun L => continuous_const.sub (L (m+1)).continuous)
      (fun t => measurable_const.sub (measurable_eval_exterior 0 m (m+1) 0 T t (by simp)))
  exact hEnd.inter hFloor

theorem coarseFiniteAiryEnvelope_shift_mem_exterior {B T M : ℝ} (hB : 0 < B)
    (hT : 0 ≤ T) (m : ℕ) {L : Ensemble}
    (hL : L ∈ coarseFiniteAiryEnvelope B T (m+1)) :
    affineShift 0 (M+(Real.log ((m+1:ℕ):ℝ))^2) L ∈ coarseReferenceExteriorEvent B T M m := by
  constructor
  · intro i
    exact ⟨(coarseFiniteAiryEnvelope_shift_bounds (M:=M) hB hL i.val (by omega) 0 ⟨le_rfl,hT⟩).1,
      (coarseFiniteAiryEnvelope_shift_bounds (M:=M) hB hL i.val (by omega) T ⟨hT,le_rfl⟩).1⟩
  · intro t ht
    exact (coarseFiniteAiryEnvelope_shift_bounds (M:=M) hB hL (m+1) (by omega) t ht).1

theorem coarseReferenceExteriorEvent_measure_half {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ (m : ℕ), K ≤ m+1 →
      ∀ (T : ℝ), 1 ≤ T → T ≤ ((m+1:ℕ):ℝ)^D → ∀ M : ℝ,
        ENNReal.ofReal (1/2:ℝ) ≤ (coarseShiftedAiryLaw A B T M (m+1))
          (coarseReferenceExteriorEvent B T M m) := by
  obtain ⟨K,hK,hHalf⟩ := coarseFiniteAiryEnvelope_measure_half hA hG hB hD
  refine ⟨K,hK,?_⟩
  intro m hm T hT hTn M
  have hDB : MeasurableSet (coarseReferenceExteriorEvent B T M m) :=
    exteriorSigma_le 0 m 0 T _ (measurableSet_coarseReferenceExteriorEvent B T M m)
  rw [coarseShiftedAiryLaw,Measure.map_apply (measurable_affineShift 0 _) hDB]
  exact (hHalf (m+1) hm T hT hTn).trans (measure_mono
    (fun L hL => coarseFiniteAiryEnvelope_shift_mem_exterior hB (by linarith only [hT]) m hL))

def coarseReferenceUpperCrossing (B T M : ℝ) (n j : ℕ) : Set Ensemble :=
  {L | ∃ t ∈ Icc 0 T,
    M+9*Real.pi^2*B^3*T^2/64-((j:ℝ)+1)^(2/3:ℝ)/B+2*(Real.log n)^2 < L j t}

theorem measurableSet_coarseReferenceUpperCrossing (B T M : ℝ) (n j : ℕ) :
    MeasurableSet (coarseReferenceUpperCrossing B T M n j) := by
  let F (L : Ensemble) (t : ℝ) := L j t-
    (M+9*Real.pi^2*B^3*T^2/64-((j:ℝ)+1)^(2/3:ℝ)/B+2*(Real.log n)^2)
  have h := measurableSet_forall_continuous_nonpos_on (Icc 0 T) F
    (fun L => (L j).continuous.sub continuous_const)
    (fun t => (measurable_eval j t).sub_const _)
  have hEq : coarseReferenceUpperCrossing B T M n j = {L | ∀ t ∈ Icc 0 T, F L t ≤ 0}ᶜ := by
    ext L
    simp only [coarseReferenceUpperCrossing,mem_setOf_eq,mem_compl_iff,not_forall,not_le,
      exists_prop,F,sub_pos]
  rw [hEq]
  exact h.compl

theorem coarseShiftedAiryLaw_upperCrossing_le {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), K ≤ n → ∀ (T : ℝ), 1 ≤ T → T ≤ (n:ℝ)^D → ∀ M : ℝ,
        ∀ j : ℕ, j < 2*n → (coarseShiftedAiryLaw A B T M n)
          (coarseReferenceUpperCrossing B T M n j) ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
  obtain ⟨K,hK,C,c,hC,hc,hTail⟩ := coarseFiniteAiryEnvelope_compl_measure_le hA hG hB hD
  refine ⟨K,hK,C,c,hC,hc,?_⟩
  intro n hn T hT hTn M j hj
  rw [coarseShiftedAiryLaw,Measure.map_apply (measurable_affineShift 0 _)
    (measurableSet_coarseReferenceUpperCrossing B T M n j)]
  refine (measure_mono (t:=(coarseFiniteAiryEnvelope B T n)ᶜ) ?_).trans (hTail n hn T hT hTn)
  rintro L ⟨t,ht,hCross⟩ hGood
  exact not_lt_of_ge (coarseFiniteAiryEnvelope_shift_bounds hB hGood j hj t ht).2 hCross

end
end AggarwalHuang
