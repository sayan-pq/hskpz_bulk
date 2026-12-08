import AHPortCompat
import AggarwalHuang.AiryCoarseReferenceAlgebra
import AggarwalHuang.AiryIndependentBrownianGibbs
import AggarwalHuang.TimeScaleGibbs
import AggarwalHuang.AffineGibbs

/-!
# Actual Brownian Gibbs reference laws with simultaneous coarse positions

The affine tilt of the Brownian rescaling has the same reference parabola
as the centered and vertically shifted reference in Lemma 4.35.  It uses
only the constructed Airy law and its proved Brownian Gibbs property.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

def coarseAffineAiry (B T : ℝ) (L : Ensemble) : Ensemble :=
  let q := airyCoarseScale B
  affineShift (T/(Real.sqrt 2*q^3)) 0 (parabolicRescale q⁻¹ L)

theorem measurable_coarseAffineAiry (B T : ℝ) : Measurable (coarseAffineAiry B T) :=
  (measurable_affineShift _ _).comp (measurable_parabolicRescale _)

theorem coarseAffineAiry_apply {B : ℝ} (_hB : 0 < B) (T : ℝ)
    (L : Ensemble) (j : ℕ) (t : ℝ) :
    coarseAffineAiry B T L j t =
      airyCoarseScale B*L j (t/(airyCoarseScale B)^2)+T*t/(Real.sqrt 2*(airyCoarseScale B)^3) := by
  simp only [coarseAffineAiry,affineShift_apply,parabolicRescale_apply,inv_inv,add_zero]
  rw [inv_pow]
  congr 1
  · congr 2
    ring
  · ring

theorem HasBrownianGibbs.coarseAffineAiry {d B : ℝ} {μ : Measure Ensemble}
    (hG : HasBrownianGibbs d μ) (hB : 0 < B) (T : ℝ) :
    HasBrownianGibbs d (μ.map (coarseAffineAiry B T)) := by
  have h := (hG.parabolic_rescale (inv_pos.mpr (airyCoarseScale_pos hB))).add_affine
    (T/(Real.sqrt 2*(airyCoarseScale B)^3)) 0
  rwa [Measure.map_map (measurable_affineShift _ _) (measurable_parabolicRescale _)] at h

theorem coarseAffineAiry_reference_error {B : ℝ} (hB : 0 < B)
    (T : ℝ) (L : Ensemble) (j : ℕ) (t : ℝ) :
    coarseAffineAiry B T L j t -
      (-t^2/(Real.sqrt 2*(airyCoarseScale B)^3)+T*t/(Real.sqrt 2*(airyCoarseScale B)^3)-
        ((j:ℝ)+1)^(2/3:ℝ)/B) =
      airyCoarseScale B*airyReferenceResidual j (t/(airyCoarseScale B)^2) L := by
  have hBase := coarse_scaled_shifted_airyReferenceHeight hB j 0 t
  simp only [zero_div,sub_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] at hBase
  rw [coarseAffineAiry_apply hB]
  unfold airyReferenceResidual
  rw [mul_sub,hBase]
  ring

def airyCoarseBand (B T Z : ℝ) : Set Ensemble :=
  {L | ∀ (j : ℕ) (t : ℝ), t ∈ Icc 0 T →
    -(3*((j:ℝ)+1)^(2/3:ℝ)/(2*B))-Z ≤ L j t ∧
    L j t ≤ 9*Real.pi^2*B^3*T^2/64-((j:ℝ)+1)^(2/3:ℝ)/(2*B)+Z}

theorem isClosed_airyCoarseBand (B T Z : ℝ) : IsClosed (airyCoarseBand B T Z) := by
  have hEq : airyCoarseBand B T Z = ⋂ (j : ℕ) (t : ℝ) (_ : t ∈ Icc 0 T),
      {L : Ensemble | -(3*((j:ℝ)+1)^(2/3:ℝ)/(2*B))-Z ≤ L j t ∧
        L j t ≤ 9*Real.pi^2*B^3*T^2/64-((j:ℝ)+1)^(2/3:ℝ)/(2*B)+Z} := by
    ext L
    simp only [airyCoarseBand,mem_setOf_eq,mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun j => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  have hEval : Continuous (fun L : Ensemble => L j t) :=
    (continuous_eval_const t).comp (continuous_apply j)
  exact (isClosed_le continuous_const hEval).inter (isClosed_le hEval continuous_const)

theorem airyUniformRankEnvelope_coarseAffineAiry_mem {B T R M : ℝ}
    (hB : 0 < B) (hR : T/(airyCoarseScale B)^2 ≤ R) {L : Ensemble}
    (hL : L ∈ airyUniformRankEnvelope (airyCoarseRankCoefficient/2) M R) :
    coarseAffineAiry B T L ∈ airyCoarseBand B T (airyCoarseScale B*M) := by
  intro j t ht
  have hq := airyCoarseScale_pos hB
  have hq2 : 0 < (airyCoarseScale B)^2 := sq_pos_of_pos hq
  have hσ : t/(airyCoarseScale B)^2 ∈ Icc (-R) R := by
    have hR0 : 0 ≤ R := (div_nonneg (ht.1.trans ht.2) hq2.le).trans hR
    exact ⟨(neg_nonpos.mpr hR0).trans (div_nonneg ht.1 hq2.le),
      (div_le_div_of_nonneg_right ht.2 hq2.le).trans hR⟩
  have hErr := mul_le_mul_of_nonneg_left (hL j _ hσ) hq.le
  have hCoeff : airyCoarseScale B*(airyCoarseRankCoefficient/2)*((j:ℝ)+1)^(2/3:ℝ) =
      ((j:ℝ)+1)^(2/3:ℝ)/(2*B) := by
    rw [show airyCoarseScale B*(airyCoarseRankCoefficient/2) =
      (airyCoarseScale B*airyCoarseRankCoefficient)/2 by ring,
      airyCoarseScale_mul_rankCoefficient hB]
    ring
  have hAbs : |coarseAffineAiry B T L j t-
      (-t^2/(Real.sqrt 2*(airyCoarseScale B)^3)+T*t/(Real.sqrt 2*(airyCoarseScale B)^3)-
        ((j:ℝ)+1)^(2/3:ℝ)/B)| ≤
      ((j:ℝ)+1)^(2/3:ℝ)/(2*B)+airyCoarseScale B*M := by
    rw [coarseAffineAiry_reference_error hB,abs_mul,abs_of_pos hq]
    refine hErr.trans_eq ?_
    rw [mul_add,←mul_assoc,hCoeff]
  have hArch := scaled_airy_arch_bounds hq ht
  rw [airyCoarseScale_archShift hB] at hArch
  have hBounds := abs_le.mp hAbs
  have hRank : ((j:ℝ)+1)^(2/3:ℝ)/B = 2*(((j:ℝ)+1)^(2/3:ℝ)/(2*B)) := by
    field_simp
  have hTriple : 3*((j:ℝ)+1)^(2/3:ℝ)/(2*B) = 3*(((j:ℝ)+1)^(2/3:ℝ)/(2*B)) := by ring
  rw [hRank] at hBounds
  rw [hTriple]
  constructor <;> linarith only [hBounds.1,hBounds.2,hArch.1,hArch.2]

/-- The actual transformed Airy law is diffusion-one Brownian Gibbs and
has a single coarse-position event, for every rank and every time, of
probability at least one half. -/
theorem exists_coarseAffineAiry_band_half {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B T : ℝ} (hB : 0 < B) (_hT : 0 ≤ T) :
    let μ := ((A : Measure Ensemble).map scaledParabolicAiry).map (coarseAffineAiry B T)
    HasBrownianGibbs 1 μ ∧ ∃ Z : ℝ, 0 ≤ Z ∧
      ENNReal.ofReal (1/2:ℝ) ≤ μ (airyCoarseBand B T Z) := by
  intro μ
  refine ⟨HasBrownianGibbs.coarseAffineAiry hG hB T,?_⟩
  let R := max 1 (T/(airyCoarseScale B)^2)
  obtain ⟨M,hM,hHalfReal,hHalf⟩ := exists_airyUniformRankEnvelope_half hA hG
    (half_pos airyCoarseRankCoefficient_pos) (le_max_left 1 (T/(airyCoarseScale B)^2))
  refine ⟨airyCoarseScale B*M,mul_nonneg (airyCoarseScale_pos hB).le hM,?_⟩
  rw [Measure.map_apply (measurable_coarseAffineAiry B T) (isClosed_airyCoarseBand _ _ _).measurableSet]
  refine hHalf.trans (measure_mono ?_)
  intro L hL
  exact airyUniformRankEnvelope_coarseAffineAiry_mem hB (le_max_right _ _) hL

/-- No input theorem is required to obtain a Brownian Gibbs comparison
law with these coarse position bounds. -/
theorem exists_brownianGibbs_coarse_band_half {B T : ℝ} (hB : 0 < B) (hT : 0 ≤ T) :
    ∃ μ : Measure Ensemble, IsProbabilityMeasure μ ∧ HasBrownianGibbs 1 μ ∧
      ∃ Z : ℝ, 0 ≤ Z ∧ ENNReal.ofReal (1/2:ℝ) ≤ μ (airyCoarseBand B T Z) := by
  obtain ⟨A,hA,hG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  let μ := ((A : Measure Ensemble).map scaledParabolicAiry).map (coarseAffineAiry B T)
  haveI : IsProbabilityMeasure ((A : Measure Ensemble).map scaledParabolicAiry) :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_coarseAffineAiry B T).aemeasurable
  obtain ⟨hG',hBand⟩ := exists_coarseAffineAiry_band_half hA hG hB hT
  exact ⟨μ,inferInstance,hG',hBand⟩

end
end AggarwalHuang
