import AHMeasureCompat
import AHPortCompat
import AggarwalHuang.AiryCoarseReferenceLaw
import AggarwalHuang.AiryFiniteRankPathEnvelope

/-!
# The exact finite-rank envelope of the actual coarse Airy reference law

Brownian scaling preserves the classical coefficient `1/B`.  The
rankwise error is exactly `log(n)^2 (j+1)^(-1/3)`; fixed scaling constants
are absorbed only into the size cutoff and the probability constants.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

def coarseAiryReferenceHeight (B T : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  -t^2/(Real.sqrt 2*(airyCoarseScale B)^3)+T*t/(Real.sqrt 2*(airyCoarseScale B)^3)-
    ((j:ℝ)+1)^(2/3:ℝ)/B

@[simp] theorem coarseAiryReferenceHeight_zero (B T : ℝ) (j : ℕ) :
    coarseAiryReferenceHeight B T j 0 = -(((j:ℝ)+1)^(2/3:ℝ)/B) := by
  simp [coarseAiryReferenceHeight]

@[simp] theorem coarseAiryReferenceHeight_endpoint (B T : ℝ) (j : ℕ) :
    coarseAiryReferenceHeight B T j T = -(((j:ℝ)+1)^(2/3:ℝ)/B) := by
  unfold coarseAiryReferenceHeight
  ring

def coarseFiniteAiryEnvelope (B T : ℝ) (n : ℕ) : Set Ensemble :=
  {L | ∀ (j : ℕ), j < 2*n → ∀ t ∈ Icc 0 T,
    |L j t-coarseAiryReferenceHeight B T j t| ≤ (Real.log n)^2*airyRankScale j}

theorem isClosed_coarseFiniteAiryEnvelope (B T : ℝ) (n : ℕ) :
    IsClosed (coarseFiniteAiryEnvelope B T n) := by
  have hEq : coarseFiniteAiryEnvelope B T n =
      ⋂ (j : ℕ) (_ : j < 2*n) (t : ℝ) (_ : t ∈ Icc 0 T),
        {L : Ensemble | |L j t-coarseAiryReferenceHeight B T j t| ≤
          (Real.log n)^2*airyRankScale j} := by
    ext L
    simp only [coarseFiniteAiryEnvelope,mem_setOf_eq,mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  exact isClosed_le
    ((((continuous_eval_const t).comp (continuous_apply j)).sub continuous_const).abs) continuous_const

theorem airyFiniteRankEnvelope_coarseAffineAiry_mem {B T R : ℝ} (hB : 0 < B)
    (n : ℕ) (hR : T/(airyCoarseScale B)^2 ≤ R) {L : Ensemble}
    (hL : L ∈ airyFiniteRankEnvelope n (airyCoarseScale B)⁻¹ R) :
    coarseAffineAiry B T L ∈ coarseFiniteAiryEnvelope B T n := by
  intro j hj t ht
  have hq := airyCoarseScale_pos hB
  have hq2 : 0 < (airyCoarseScale B)^2 := sq_pos_of_pos hq
  have hR0 : 0 ≤ R := (div_nonneg (ht.1.trans ht.2) hq2.le).trans hR
  have hσ : t/(airyCoarseScale B)^2 ∈ Icc (-R) R :=
    ⟨(neg_nonpos.mpr hR0).trans (div_nonneg ht.1 hq2.le),
      (div_le_div_of_nonneg_right ht.2 hq2.le).trans hR⟩
  have h := mul_le_mul_of_nonneg_left (hL j hj _ hσ) hq.le
  change |coarseAffineAiry B T L j t-
    (-t^2/(Real.sqrt 2*(airyCoarseScale B)^3)+T*t/(Real.sqrt 2*(airyCoarseScale B)^3)-
      ((j:ℝ)+1)^(2/3:ℝ)/B)| ≤ _
  rw [coarseAffineAiry_reference_error hB,abs_mul,abs_of_pos hq]
  refine h.trans_eq ?_
  rw [←mul_assoc,←mul_assoc,mul_inv_cancel₀ hq.ne',one_mul]

/-- The actual coarse Airy law has the exact reference coefficient and
the logarithmic-square finite-rank error, uniformly on polynomial time
windows after a cutoff depending on `B` and the polynomial exponent. -/
theorem coarseFiniteAiryEnvelope_compl_measure_le {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), K ≤ n → ∀ (T : ℝ), 1 ≤ T → T ≤ (n:ℝ)^D →
        (((A : Measure Ensemble).map scaledParabolicAiry).map (coarseAffineAiry B T))
          (coarseFiniteAiryEnvelope B T n)ᶜ ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
  have hq := airyCoarseScale_pos hB
  obtain ⟨K,hK,C,c,hC,hc,hTail⟩ := airyFiniteRankEnvelope_compl_measure_le hA hG
    (show 0 ≤ D+1 by linarith only [hD]) (inv_pos.mpr hq)
  let K' := max K ⌈((airyCoarseScale B)^2)⁻¹⌉₊
  refine ⟨K',hK.trans (le_max_left _ _),C,c,hC,hc,?_⟩
  intro n hn T hT hTn
  have hKn : K ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := hK.trans hKn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnP : 0 < (n:ℝ) := by linarith only [hn1]
  have hScale : ((airyCoarseScale B)^2)⁻¹ ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right K _).trans hn)
  let R := max 1 (T/(airyCoarseScale B)^2)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hTR : T/(airyCoarseScale B)^2 ≤ R := le_max_right _ _
  have hRPow : R ≤ (n:ℝ)^(D+1) := by
    apply max_le
    · exact Real.one_le_rpow hn1 (by linarith only [hD])
    · rw [Real.rpow_add hnP,Real.rpow_one,div_eq_mul_inv]
      exact mul_le_mul hTn hScale (inv_nonneg.mpr (sq_nonneg _))
        (Real.rpow_nonneg hnP.le _)
  rw [Measure.map_apply (measurable_coarseAffineAiry B T)
    (isClosed_coarseFiniteAiryEnvelope B T n).measurableSet.compl]
  refine (measure_mono (t := (airyFiniteRankEnvelope n (airyCoarseScale B)⁻¹ R)ᶜ) ?_).trans
    (hTail n hKn R hR1 hRPow)
  intro L hL
  exact fun hGood => hL (airyFiniteRankEnvelope_coarseAffineAiry_mem hB n hTR hGood)

theorem coarseFiniteAiryEnvelope_measure_half {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ (n : ℕ), K ≤ n → ∀ (T : ℝ), 1 ≤ T → T ≤ (n:ℝ)^D →
      ENNReal.ofReal (1/2:ℝ) ≤
        (((A : Measure Ensemble).map scaledParabolicAiry).map (coarseAffineAiry B T))
          (coarseFiniteAiryEnvelope B T n) := by
  obtain ⟨K,hK,C,c,hC,hc,hTail⟩ := coarseFiniteAiryEnvelope_compl_measure_le hA hG hB hD
  let Q := 1+|Real.log (2*C)|/c
  let K' := max K ⌈Real.exp Q⌉₊
  refine ⟨K',hK.trans (le_max_left _ _),?_⟩
  intro n hn T hT hTn
  have hKn : K ≤ n := (le_max_left _ _).trans hn
  have hnP : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hExpQ : Real.exp Q ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right K _).trans hn)
  have hLogQ : Q ≤ Real.log n := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos Q) hExpQ
  have hQ1 : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  have hLog1 : 1 ≤ Real.log n := hQ1.trans hLogQ
  have hExponent : Real.log (2*C) ≤ c*(Real.log n)^2 := by
    have h₁ : |Real.log (2*C)| ≤ c*Real.log n := by
      have h := mul_le_mul_of_nonneg_left hLogQ hc.le
      dsimp only [Q] at h
      have hEq : c*(1+|Real.log (2*C)|/c)=c+|Real.log (2*C)| := by field_simp
      rw [hEq] at h
      linarith only [h,hc]
    have h₂ : c*Real.log n ≤ c*(Real.log n)^2 := by
      nlinarith only [mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hLog1)
        (show 0 ≤ Real.log n by linarith only [hLog1]))]
    exact (le_abs_self _).trans (h₁.trans h₂)
  have hBound : C*Real.exp (-c*(Real.log n)^2) ≤ (1/2:ℝ) := by
    calc
      _ ≤ C*Real.exp (-Real.log (2*C)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hExponent])) hC.le
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity : 0<2*C)]; field_simp
  let μ := ((A : Measure Ensemble).map scaledParabolicAiry).map (coarseAffineAiry B T)
  haveI : IsProbabilityMeasure ((A : Measure Ensemble).map scaledParabolicAiry) :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_coarseAffineAiry B T).aemeasurable
  have hBad : μ (coarseFiniteAiryEnvelope B T n)ᶜ ≤ ENNReal.ofReal (1/2:ℝ) :=
    (hTail n hKn T hT hTn).trans (ENNReal.ofReal_le_ofReal hBound)
  have hBadReal : μ.real (coarseFiniteAiryEnvelope B T n)ᶜ ≤ (1/2:ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad
    simpa only [Measure.real,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] using h
  have hMass := measureReal_add_measureReal_compl (μ:=μ)
    (isClosed_coarseFiniteAiryEnvelope B T n).measurableSet
  rw [measureReal_univ_eq_one] at hMass
  have hGood : (1/2:ℝ) ≤ μ.real (coarseFiniteAiryEnvelope B T n) := by
    linarith only [hBadReal,hMass]
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ (coarseFiniteAiryEnvelope B T n))]
  exact ENNReal.ofReal_le_ofReal hGood

/-- Shifting the exact envelope by `M+log(n)^2` puts every retained rank
above the paper's coarse lower profile throughout `[0,T]`. -/
theorem coarseFiniteAiryEnvelope_shift_bounds {B T M : ℝ} (hB : 0 < B)
    {n : ℕ} {L : Ensemble} (hL : L ∈ coarseFiniteAiryEnvelope B T n)
    (j : ℕ) (hj : j < 2*n) (t : ℝ) (ht : t ∈ Icc 0 T) :
    M-((j:ℝ)+1)^(2/3:ℝ)/B ≤ affineShift 0 (M+(Real.log n)^2) L j t ∧
      affineShift 0 (M+(Real.log n)^2) L j t ≤
        M+9*Real.pi^2*B^3*T^2/64-((j:ℝ)+1)^(2/3:ℝ)/B+2*(Real.log n)^2 := by
  have hErr := abs_le.mp (hL j hj t ht)
  have hScale : (Real.log n)^2*airyRankScale j ≤ (Real.log n)^2 :=
    mul_le_of_le_one_right (sq_nonneg _) (airyRankScale_le_one j)
  have hArch := scaled_airy_arch_bounds (airyCoarseScale_pos hB) ht
  rw [airyCoarseScale_archShift hB] at hArch
  simp only [affineShift_apply,zero_mul,zero_add]
  dsimp only [coarseAiryReferenceHeight] at hErr
  constructor <;> linarith only [hErr.1,hErr.2,hScale,hArch.1,hArch.2]

end
end AggarwalHuang
