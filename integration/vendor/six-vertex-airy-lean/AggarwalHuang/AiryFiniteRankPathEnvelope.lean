import AggarwalHuang.AiryUniformRankEnvelope

/-!
# Uniform logarithmic-square path rigidity for the first `2n` Airy ranks

A finite union of the actual rankwise path estimates absorbs every
fixed polynomial time-window length into the logarithmic-square tail.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

def airyFiniteRankEnvelope (n : ℕ) (a T : ℝ) : Set Ensemble :=
  {L | ∀ (j : ℕ), j < 2*n → ∀ t ∈ Icc (-T) T,
    |airyReferenceResidual j t L| ≤ a*(Real.log n)^2*airyRankScale j}

theorem isClosed_airyFiniteRankEnvelope (n : ℕ) (a T : ℝ) :
    IsClosed (airyFiniteRankEnvelope n a T) := by
  have hEq : airyFiniteRankEnvelope n a T =
      ⋂ (j : ℕ) (_ : j < 2*n) (t : ℝ) (_ : t ∈ Icc (-T) T),
        {L : Ensemble | |airyReferenceResidual j t L| ≤ a*(Real.log n)^2*airyRankScale j} := by
    ext L
    simp only [airyFiniteRankEnvelope,mem_setOf_eq,mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  exact isClosed_le
    ((((continuous_eval_const t).comp (continuous_apply j)).sub continuous_const).abs) continuous_const

theorem compl_airyFiniteRankEnvelope (n : ℕ) (a T : ℝ) :
    (airyFiniteRankEnvelope n a T)ᶜ =
      {L | ∃ (j : ℕ), j < 2*n ∧ ∃ t ∈ Icc (-T) T,
        a*(Real.log n)^2*airyRankScale j < |airyReferenceResidual j t L|} := by
  ext L
  simp only [airyFiniteRankEnvelope,mem_compl_iff,mem_setOf_eq,not_forall,not_le,exists_prop]

theorem airyReferenceDeviation_first_two_mul_rank {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {D a : ℝ} (_hD : 0 ≤ D) (ha : 0 < a) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), K ≤ n → ∀ (T : ℝ), 1 ≤ T → T ≤ (n:ℝ)^D →
        ((A : Measure Ensemble).map scaledParabolicAiry)
          {L | ∃ (j : ℕ), j < 2*n ∧ ∃ t ∈ Icc (-T) T,
            a*(Real.log n)^2*airyRankScale j < |airyReferenceResidual j t L|} ≤
              ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
  obtain ⟨B,C,c,hB,hC,hc,hTail⟩ := airyReferenceDeviation_path hA hG
  let Q := max 1 (max (2*B/a) (2*(D+1)/(c*a)))
  let K := max 3 ⌈Real.exp Q⌉₊
  have hca : 0 < c*a := mul_pos hc ha
  refine ⟨K,le_max_left _ _,2*C,c*a/2,by positivity,by positivity,?_⟩
  intro n hn T hT hTn
  have hn3 : 3 ≤ n := (le_max_left 3 _).trans hn
  have hn3r : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hnP : 0 < (n:ℝ) := by linarith only [hn3r]
  have hLog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith only [hn3r])
  have hExpQ : Real.exp Q ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 ⌈Real.exp Q⌉₊).trans hn)
  have hLogQ : Q ≤ Real.log n := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos Q) hExpQ
  have hLogB : 2*B/a ≤ Real.log n :=
    (le_max_left _ _).trans ((le_max_right 1 _).trans hLogQ)
  have hLogD : 2*(D+1)/(c*a) ≤ Real.log n :=
    (le_max_right _ _).trans ((le_max_right 1 _).trans hLogQ)
  have hThreshold : 2*B*Real.log n ≤ a*(Real.log n)^2 := by
    have h₁ : 2*B ≤ a*Real.log n := (div_le_iff₀ ha).mp hLogB |>.trans_eq (by ring)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hLog0]
  have hExponent : (D+1)*Real.log n ≤ (c*a/2)*(Real.log n)^2 := by
    have h₁ : 2*(D+1) ≤ c*a*Real.log n :=
      (div_le_iff₀ hca).mp hLogD |>.trans_eq (by ring)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hLog0]
  let μ := (A : Measure Ensemble).map scaledParabolicAiry
  let E (j : Fin (2*n)) : Set Ensemble := {L | ∃ t ∈ Icc (-T) T,
    a*(Real.log n)^2*airyRankScale j.val < |airyReferenceResidual j.val t L|}
  have hE (j : Fin (2*n)) : μ (E j) ≤ ENNReal.ofReal (C*T*Real.exp (-c*(a*(Real.log n)^2))) := by
    apply hTail j.val T (a*(Real.log n)^2) hT
    have hj : (j.val:ℝ)+2 ≤ (n:ℝ)^2 := by
      have hjn : (j.val:ℝ) < 2*(n:ℝ) := by exact_mod_cast j.isLt
      have hjn' : (j.val:ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast j.isLt
      nlinarith only [hjn',hn3r,mul_nonneg (sub_nonneg.mpr hn3r) hnP.le]
    have hLj : Real.log ((j.val:ℝ)+2) ≤ 2*Real.log n := by
      have h := Real.log_le_log (by positivity : 0 < (j.val:ℝ)+2) hj
      simpa only [Real.log_pow,Nat.cast_ofNat] using h
    exact (mul_le_mul_of_nonneg_left hLj hB.le).trans (by nlinarith only [hThreshold])
  have hSub : {L | ∃ (j : ℕ), j < 2*n ∧ ∃ t ∈ Icc (-T) T,
      a*(Real.log n)^2*airyRankScale j < |airyReferenceResidual j t L|} ⊆ ⋃ j, E j := by
    rintro L ⟨j,hj,t,ht,hL⟩
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,t,ht,hL⟩
  have hUnion : μ (⋃ j, E j) ≤ ENNReal.ofReal ((2*(n:ℝ))*(C*T*Real.exp (-c*(a*(Real.log n)^2)))) := by
    refine (measure_iUnion_le E).trans ((ENNReal.tsum_le_tsum hE).trans_eq ?_)
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    norm_num
  refine (measure_mono hSub).trans (hUnion.trans (ENNReal.ofReal_le_ofReal ?_))
  have hPow : (n:ℝ)*(n:ℝ)^D = Real.exp ((D+1)*Real.log n) := by
    rw [Real.rpow_def_of_pos hnP,
      show (D+1)*Real.log n=Real.log n*D+Real.log n by ring,
      Real.exp_add,Real.exp_log hnP]
    ring
  calc
    _ ≤ (2*(n:ℝ))*(C*(n:ℝ)^D*Real.exp (-c*(a*(Real.log n)^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTn hC.le) (by positivity)) (by positivity)
    _ = (2*C)*Real.exp ((D+1)*Real.log n-c*a*(Real.log n)^2) := by
      rw [Real.exp_sub,←hPow,
        show -c*(a*(Real.log n)^2)=-(c*a*(Real.log n)^2) by ring,Real.exp_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hExponent]))
      (by positivity)

theorem airyFiniteRankEnvelope_compl_measure_le {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 < a) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), K ≤ n → ∀ (T : ℝ), 1 ≤ T → T ≤ (n:ℝ)^D →
        ((A : Measure Ensemble).map scaledParabolicAiry) (airyFiniteRankEnvelope n a T)ᶜ ≤
          ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
  simpa only [compl_airyFiniteRankEnvelope] using
    airyReferenceDeviation_first_two_mul_rank hA hG hD ha

end
end AggarwalHuang
