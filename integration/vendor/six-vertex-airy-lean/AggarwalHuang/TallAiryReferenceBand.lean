import AggarwalHuang.AiryPathRigidity
import AggarwalHuang.TallReferenceComparison

/-!
# A uniform Airy reference band for a tall rectangle

The verified all-time rank estimate can be summed over a fixed
multiple of the growing rank. A squared logarithm pays for both the
length of the window and the rank union.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

def tallAiryReferenceBand (n : ℕ) (T e : ℝ) : Set Ensemble :=
  {X | ∀ i < n, ∀ t ∈ Icc (-T) T, |X i t-airyReferenceHeight i t| ≤ e}

theorem isClosed_tallAiryReferenceBand (n : ℕ) (T e : ℝ) :
    IsClosed (tallAiryReferenceBand n T e) := by
  let F (i : Fin n) (t : Icc (-T) T) :=
    {X : Ensemble | |X i.val t-airyReferenceHeight i.val t| ≤ e}
  have hEq : tallAiryReferenceBand n T e = ⋂ i : Fin n, ⋂ t : Icc (-T) T, F i t := by
    ext X
    simp only [tallAiryReferenceBand,F,mem_setOf_eq,mem_iInter]
    exact ⟨fun h i t => h i i.isLt t t.2,fun h i hi t ht => h ⟨i,hi⟩ ⟨t,ht⟩⟩
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_iInter fun t =>
    isClosed_le (((continuous_eval_const (x := (t:ℝ))).comp
      (continuous_apply i.val)).sub continuous_const).abs continuous_const

private theorem airyRankScale_le_one (i : ℕ) : airyRankScale i ≤ 1 := by
  have h : (1:ℝ) ≤ (i:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  unfold airyRankScale
  simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
    (by norm_num : (0:ℝ) < 1) h (by norm_num : -(1/3:ℝ) ≤ 0)

theorem eventually_tallAiryReferenceBand_exponential
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    : ∃ c > 0, ∀ (P : ℕ) {D : ℝ}, 0 ≤ D → ∀ᶠ k : ℕ in atTop,
      ((A : Measure Ensemble).map scaledParabolicAiry)
        (tallAiryReferenceBand (P*k+1) (max 1 (D*onScaleTime k)) ((Real.log (k:ℝ))^2))ᶜ ≤
          ENNReal.ofReal (Real.exp (-c*(Real.log (k:ℝ))^2)) := by
  let μ := (A : Measure Ensemble).map scaledParabolicAiry
  obtain ⟨B,C,c,hB,hC,hc,hTail⟩ := airyReferenceDeviation_path hA hAG
  refine ⟨c/2,half_pos hc,?_⟩
  intro P D hD
  let M := C*(D+1)*((P:ℝ)+1)
  have hM : 0 < M := by dsimp only [M]; positivity
  let Q := max (Real.log ((P:ℝ)+2)) (2*B)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually_ge_atTop Q,hLog.eventually_ge_atTop (Real.log M),
    hLog.eventually_ge_atTop (6/c),eventually_gt_atTop (0:ℕ)] with k hL hLogM h6 hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  let T := max 1 (D*onScaleTime k)
  let r := Real.log (k:ℝ)
  let n := P*k+1
  have hQ : Q ≤ r := hL
  have hr : 0 ≤ r := Real.log_nonneg hk₁
  have hT : 1 ≤ T := le_max_left _ _
  have hBound (i : Fin n) : B*Real.log ((i:ℝ)+2) ≤ r^2 := by
    have hNi : (i:ℝ) ≤ (P:ℝ)*(k:ℝ) := by
      have hI : i.val ≤ P*k := by have hi := i.isLt; unfold n at hi; omega
      exact_mod_cast hI
    have hArg : (i:ℝ)+2 ≤ ((P:ℝ)+2)*(k:ℝ) := by
      nlinarith only [hNi,hk₁]
    have hLogi := Real.log_le_log (by positivity : 0 < (i:ℝ)+2) hArg
    rw [Real.log_mul (by positivity) hk'.ne'] at hLogi
    have hP := (le_max_left (Real.log ((P:ℝ)+2)) (2*B)).trans hQ
    have hB' := (le_max_right (Real.log ((P:ℝ)+2)) (2*B)).trans hQ
    exact (mul_le_mul_of_nonneg_left hLogi hB.le).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hP hB.le,mul_nonneg hr (sub_nonneg.mpr hB')])
  let E (i : Fin n) := {X : Ensemble | ∃ t ∈ Icc (-T) T,
    r^2*airyRankScale i.val < |airyReferenceResidual i.val t X|}
  have hSub : (tallAiryReferenceBand n T (r^2))ᶜ ⊆ ⋃ i : Fin n, E i := by
    intro X hX
    change ¬ ∀ i < n, ∀ t ∈ Icc (-T) T, |X i t-airyReferenceHeight i t| ≤ r^2 at hX
    push_neg at hX
    obtain ⟨i,hi,t,ht,hX⟩ := hX
    refine mem_iUnion.mpr ⟨⟨i,hi⟩, t,ht,?_⟩
    exact (mul_le_of_le_one_right (sq_nonneg r) (airyRankScale_le_one i)).trans_lt hX
  have hEach (i : Fin n) : μ (E i) ≤ ENNReal.ofReal (C*T*Real.exp (-c*r^2)) :=
    hTail i.val T (r^2) hT (hBound i)
  change μ (tallAiryReferenceBand n T (r^2))ᶜ ≤ _
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ E).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => hEach i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hT₀ : 0 ≤ T := hT.trans' zero_le_one
  have hT' : T ≤ (D+1)*(k:ℝ) := by
    have hK : onScaleTime k ≤ (k:ℝ) := by
      unfold onScaleTime
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk₁
        (by norm_num : (1:ℝ)/3 ≤ 1)
    unfold T
    exact max_le (by nlinarith only [hk₁,mul_nonneg hD hk'.le])
      (by nlinarith only [mul_le_mul_of_nonneg_left hK hD])
  have hN : (n:ℝ) ≤ ((P:ℝ)+1)*(k:ℝ) := by
    simp only [n,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    linarith only [hk₁]
  change Real.log M ≤ r at hLogM
  have hPoly : M*(k:ℝ)^2 ≤ Real.exp ((c/2)*r^2) := by
    have h6' : 6 ≤ r*c := (div_le_iff₀ hc).mp h6
    have hE : Real.log M+2*r ≤ (c/2)*r^2 := by
      nlinarith only [hLogM,mul_nonneg hr (sub_nonneg.mpr h6')]
    have h := Real.exp_le_exp.mpr hE
    rw [Real.exp_add,Real.exp_log hM,show (2:ℝ)*r = (2:ℕ)*r from rfl,
      Real.exp_nat_mul,show Real.exp r=(k:ℝ) from Real.exp_log hk'] at h
    exact h
  have hNE : (n:ℝ)*(C*T*Real.exp (-c*r^2)) ≤ M*(k:ℝ)^2*Real.exp (-c*r^2) := by
    calc
      _ ≤ (((P:ℝ)+1)*(k:ℝ))*(C*((D+1)*(k:ℝ))*Real.exp (-c*r^2)) := by
        apply mul_le_mul hN _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' hC.le) (Real.exp_nonneg _)
      _ = _ := by dsimp only [M]; ring
  calc
    _ ≤ Real.exp ((c/2)*r^2)*Real.exp (-c*r^2) :=
      hNE.trans (mul_le_mul_of_nonneg_right hPoly (Real.exp_nonneg _))
    _ = Real.exp (-(c/2)*r^2) := by rw [← Real.exp_add]; congr 1; ring

theorem eventually_tallAiryReferenceBand
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (P : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      ((A : Measure Ensemble).map scaledParabolicAiry)
        (tallAiryReferenceBand (P*k+1) (max 1 (D*onScaleTime k)) ((Real.log (k:ℝ))^2))ᶜ ≤
          ENNReal.ofReal (C/(k:ℝ)^3) := by
  obtain ⟨c,hc,h⟩ := eventually_tallAiryReferenceBand_exponential hA hAG
  refine ⟨1,zero_lt_one,?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h P hD,hLog.eventually_ge_atTop (3/c),eventually_ge_atTop (1:ℕ)] with k hk hcut hk₁
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk₁
  have hR : 3 ≤ Real.log (k:ℝ)*c := (div_le_iff₀ hc).mp hcut
  have hExp := Real.exp_le_exp.mpr
    (show -c*(Real.log (k:ℝ))^2 ≤ -(3*Real.log (k:ℝ)) by
      nlinarith only [mul_nonneg (Real.log_nonneg (show (1:ℝ) ≤ (k:ℝ) by exact_mod_cast hk₁)) (sub_nonneg.mpr hR)])
  rw [Real.exp_neg,show (3:ℝ)*Real.log (k:ℝ) = (3:ℕ)*Real.log (k:ℝ) from rfl,
    Real.exp_nat_mul,Real.exp_log hk',← one_div] at hExp
  exact hk.trans (ENNReal.ofReal_le_ofReal hExp)

end

end AggarwalHuang
