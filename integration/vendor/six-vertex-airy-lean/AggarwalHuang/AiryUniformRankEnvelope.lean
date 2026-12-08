import AHMeasureCompat
import AHPortCompat
import AggarwalHuang.AiryPathRigidity

/-!
# A simultaneous coarse envelope for all Airy ranks

The rankwise Airy rigidity estimate is summed with a geometric weight.
The additive error has an exponential tail, with any prescribed positive
coefficient in front of the classical rank growth.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

private theorem log_one_add_le_positive_linear {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    Real.log (1+u) ≤ δ*u+δ+|Real.log δ| := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hδ (by linarith : 0 < 1+u))
  rw [Real.log_mul hδ.ne' (by linarith : 1+u ≠ 0)] at h
  linarith [neg_le_abs (Real.log δ)]

theorem airyRankScale_le_one (j : ℕ) : airyRankScale j ≤ 1 := by
  unfold airyRankScale
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by norm_num)

theorem rank_mul_airyRankScale (j : ℕ) :
    ((j:ℝ)+1)*airyRankScale j = ((j:ℝ)+1)^(2/3:ℝ) := by
  unfold airyRankScale
  calc
    _ = ((j:ℝ)+1)^(1:ℝ)*((j:ℝ)+1)^(-(1/3:ℝ)) := by rw [Real.rpow_one]
    _ = ((j:ℝ)+1)^(1+(-(1/3:ℝ))) := (Real.rpow_add (by positivity) _ _).symm
    _ = _ := by norm_num

def airyUniformRankEnvelope (ε M T : ℝ) : Set Ensemble :=
  {L | ∀ (j : ℕ) (t : ℝ), t ∈ Icc (-T) T →
    |airyReferenceResidual j t L| ≤ ε*((j:ℝ)+1)^(2/3:ℝ)+M}

theorem isClosed_airyUniformRankEnvelope (ε M T : ℝ) :
    IsClosed (airyUniformRankEnvelope ε M T) := by
  have hEq : airyUniformRankEnvelope ε M T =
      ⋂ (j : ℕ) (t : ℝ) (_ : t ∈ Icc (-T) T),
        {L : Ensemble | |airyReferenceResidual j t L| ≤ ε*((j:ℝ)+1)^(2/3:ℝ)+M} := by
    ext L
    simp only [airyUniformRankEnvelope,mem_setOf_eq,mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun j => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  apply isClosed_le _ continuous_const
  exact ((((continuous_eval_const t).comp (continuous_apply j)).sub continuous_const).abs)

theorem compl_airyUniformRankEnvelope (ε M T : ℝ) :
    (airyUniformRankEnvelope ε M T)ᶜ =
      {L | ∃ (j : ℕ) (t : ℝ), t ∈ Icc (-T) T ∧
        ε*((j:ℝ)+1)^(2/3:ℝ)+M < |airyReferenceResidual j t L|} := by
  ext L
  simp only [airyUniformRankEnvelope,mem_compl_iff,mem_setOf_eq,not_forall,not_le,
    exists_prop]

/-- Every rank is controlled on a compact time window by an arbitrarily
small multiple of its classical depth plus one common random additive error. -/
theorem airyReferenceDeviation_uniform_rank {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K C c : ℝ, 0 ≤ K ∧ 0 < C ∧ 0 < c ∧
      ∀ (T M : ℝ), 1 ≤ T → K ≤ M →
        ((A : Measure Ensemble).map scaledParabolicAiry)
          {L | ∃ (j : ℕ) (t : ℝ), t ∈ Icc (-T) T ∧
            ε*((j:ℝ)+1)^(2/3:ℝ)+M < |airyReferenceResidual j t L|} ≤
              ENNReal.ofReal (C*T*Real.exp (-c*M)) := by
  obtain ⟨B,C,c,hB,hC,hc,hTail⟩ := airyReferenceDeviation_path hA hG
  let δ := ε/B
  let K := B*(δ+|Real.log δ|)
  let q := Real.exp (-c*ε)
  have hδ : 0 < δ := div_pos hε hB
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hq' : q < 1 := by
    change Real.exp (-c*ε) < 1
    rw [Real.exp_lt_one_iff]
    nlinarith only [mul_pos hc hε]
  have hden : 0 < 1-q := sub_pos.mpr hq'
  refine ⟨K,C/(1-q),c,hK,div_pos hC hden,hc,?_⟩
  intro T M hT hM
  let μ := (A : Measure Ensemble).map scaledParabolicAiry
  let F (j : ℕ) : Set Ensemble := {L | ∃ t ∈ Icc (-T) T,
    (ε*((j:ℝ)+1)+M)*airyRankScale j < |airyReferenceResidual j t L|}
  have hM0 : 0 ≤ M := hK.trans hM
  have hF (j : ℕ) : μ (F j) ≤ ENNReal.ofReal ((C*T*Real.exp (-c*M))*q^j) := by
    have hLog : B*Real.log ((j:ℝ)+2) ≤ ε*((j:ℝ)+1)+M := by
      have h := mul_le_mul_of_nonneg_left
        (log_one_add_le_positive_linear hδ (by positivity : 0 ≤ (j:ℝ)+1)) hB.le
      have hδB : B*δ=ε := by dsimp only [δ]; field_simp
      have hArg : 1+((j:ℝ)+1)=(j:ℝ)+2 := by ring
      rw [hArg] at h
      dsimp only [K] at hM
      nlinarith only [h,hM,hδB]
    refine (hTail j T (ε*((j:ℝ)+1)+M) hT hLog).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hExp : Real.exp (-c*(ε*((j:ℝ)+1)+M)) = Real.exp (-c*M)*q^(j+1) := by
      rw [show -c*(ε*((j:ℝ)+1)+M) = -c*M + ((j+1:ℕ):ℝ)*(-c*ε) by push_cast; ring,
        Real.exp_add,Real.exp_nat_mul]
    rw [hExp,pow_succ]
    have hq1 : q ≤ 1 := hq'.le
    nlinarith only [mul_le_mul_of_nonneg_left hq1
      (show 0 ≤ C*T*Real.exp (-c*M)*q^j by positivity)]
  have hSub : {L | ∃ (j : ℕ) (t : ℝ), t ∈ Icc (-T) T ∧
      ε*((j:ℝ)+1)^(2/3:ℝ)+M < |airyReferenceResidual j t L|} ⊆ ⋃ j, F j := by
    rintro L ⟨j,t,ht,hL⟩
    refine mem_iUnion.mpr ⟨j,t,ht,lt_of_le_of_lt ?_ hL⟩
    rw [add_mul,mul_assoc,rank_mul_airyRankScale]
    exact add_le_add_right (mul_le_of_le_one_right hM0 (airyRankScale_le_one j)) _
  refine (measure_mono hSub).trans ((measure_iUnion_le F).trans
    ((ENNReal.tsum_le_tsum hF).trans_eq ?_))
  have hSum := summable_geometric_of_lt_one hq hq'
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (hSum.mul_left (C*T*Real.exp (-c*M))),tsum_mul_left,
    tsum_geometric_of_lt_one hq hq']
  congr 1
  ring

/-- A single event of probability at least one half controls every rank
throughout the prescribed compact time interval. -/
theorem exists_airyUniformRankEnvelope_half {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {ε T : ℝ} (hε : 0 < ε) (hT : 1 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧
      (1/2:ℝ) ≤ ((A : Measure Ensemble).map scaledParabolicAiry).real
        (airyUniformRankEnvelope ε M T) ∧
      ENNReal.ofReal (1/2:ℝ) ≤ ((A : Measure Ensemble).map scaledParabolicAiry)
        (airyUniformRankEnvelope ε M T) := by
  obtain ⟨K,C,c,hK,hC,hc,hTail⟩ := airyReferenceDeviation_uniform_rank hA hG hε
  let μ := (A : Measure Ensemble).map scaledParabolicAiry
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  let M := K+|Real.log (2*C*T)|/c
  have hM : K ≤ M := le_add_of_nonneg_right (by positivity)
  have hM0 : 0 ≤ M := hK.trans hM
  have hCT : 0 < 2*C*T := mul_pos (mul_pos (by norm_num) hC) (by linarith only [hT])
  have hCM : Real.log (2*C*T) ≤ c*M := by
    have hEq : c*M=c*K+|Real.log (2*C*T)| := by dsimp only [M]; field_simp
    rw [hEq]
    linarith only [le_abs_self (Real.log (2*C*T)),mul_nonneg hc.le hK]
  have hExp : Real.exp (-c*M) ≤ (2*C*T)⁻¹ := by
    calc
      _ ≤ Real.exp (-Real.log (2*C*T)) := Real.exp_le_exp.mpr (by linarith only [hCM])
      _ = _ := by rw [Real.exp_neg,Real.exp_log hCT]
  have hProd : C*T*Real.exp (-c*M) ≤ (1/2:ℝ) := by
    calc
      _ ≤ C*T*(2*C*T)⁻¹ := mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = _ := by field_simp
  have hBad : μ (airyUniformRankEnvelope ε M T)ᶜ ≤ ENNReal.ofReal (1/2:ℝ) := by
    rw [compl_airyUniformRankEnvelope]
    exact (hTail T M hT hM).trans (ENNReal.ofReal_le_ofReal hProd)
  have hBadReal : μ.real (airyUniformRankEnvelope ε M T)ᶜ ≤ (1/2:ℝ) := by
    have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hBad
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] using h
  have hMass := measureReal_add_measureReal_compl (μ:=μ)
    (isClosed_airyUniformRankEnvelope ε M T).measurableSet
  rw [measureReal_univ_eq_one] at hMass
  have hGood : (1/2:ℝ) ≤ μ.real (airyUniformRankEnvelope ε M T) := by
    linarith only [hBadReal,hMass]
  refine ⟨M,hM0,hGood,?_⟩
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ (airyUniformRankEnvelope ε M T))]
  exact ENNReal.ofReal_le_ofReal hGood

end
end AggarwalHuang
