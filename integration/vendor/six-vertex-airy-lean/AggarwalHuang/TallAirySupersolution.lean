import AHPortCompat
import AggarwalHuang.TallAiryReferenceBand
import AggarwalHuang.TimeScaleGibbs
import AggarwalHuang.TallRectangleBoundary
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Airy supersolution in Appendix 21.3

The parabolic scaling makes the rank decay exactly the one in BTR.
A vertical shift cancels the parabola at the outer endpoints and
leaves a uniformly lower wall on the whole interval.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private def tallAiryDepth : ℝ := (2:ℝ)^(-(7/6:ℝ))*(3*Real.pi)^(2/3:ℝ)

private theorem tallAiryDepth_pos : 0 < tallAiryDepth := by unfold tallAiryDepth; positivity

private theorem tallAiryDepth_cube :
    16*tallAiryDepth^3/Real.sqrt 2 = 9*Real.pi^2 := by
  have hTwo : ((2:ℝ)^(-(7/6:ℝ)))^3 = (2:ℝ)^(-(7/2:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hPi : ((3*Real.pi)^(2/3:ℝ))^3 = (3*Real.pi)^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    have h : (2/3:ℝ)*((3:ℕ):ℝ) = ((2:ℕ):ℝ) := by norm_num
    rw [h,Real.rpow_natCast]
  have hS : (2:ℝ)^(-(7/2:ℝ))/Real.sqrt 2 = (1:ℝ)/16 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_sub (by norm_num : (0:ℝ)<2),
      show -(7/2:ℝ)-1/2 = -((4:ℕ):ℝ) by norm_num,Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      Real.rpow_natCast]
    norm_num
  unfold tallAiryDepth
  rw [mul_pow,hTwo,hPi]
  calc
    _ = 16*((2:ℝ)^(-(7/2:ℝ))/Real.sqrt 2)*(3*Real.pi)^2 := by ring
    _ = _ := by rw [hS]; ring

private theorem rescale_airyReferenceHeight {B : ℝ} (hB : 0 < B) (i : ℕ) (t : ℝ) :
    let σ := tallAiryDepth*B
    σ⁻¹*airyReferenceHeight i (σ^2*t) =
      -(σ^3*t^2/Real.sqrt 2)-B⁻¹*onScaleRankHeight i := by
  intro σ
  have hσ : 0 < σ := mul_pos tallAiryDepth_pos hB
  have hD : σ⁻¹*tallAiryDepth = B⁻¹ := by
    change (tallAiryDepth*B)⁻¹*tallAiryDepth = B⁻¹
    field_simp [tallAiryDepth_pos.ne',hB.ne']
  have hT : σ⁻¹*((σ^2*t)^2/Real.sqrt 2) = σ^3*t^2/Real.sqrt 2 := by
    field_simp [hσ.ne',show Real.sqrt 2 ≠ 0 by positivity]
  unfold airyReferenceHeight onScaleRankHeight
  rw [mul_sub,mul_neg,hT,← mul_assoc]
  change _ - (σ⁻¹*tallAiryDepth)*((i:ℝ)+1)^(2/3:ℝ) = _
  rw [hD]

private theorem eventually_tallAiryShiftError {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, 2*(σ⁻¹*(Real.log (k:ℝ))^2) ≤ onScaleTime k^2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 2/3) 2 (by norm_num)).bound (half_pos hσ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with k hk
  change ‖(Real.log (k:ℝ))^(2:ℝ)‖ ≤ σ/2*‖(k:ℝ)^(2/3:ℝ)‖ at hk
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hk
  change (Real.log (k:ℝ))^2 ≤ σ/2*(k:ℝ)^(2/3:ℝ) at hk
  rw [← onScaleTime_sq] at hk
  have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*σ⁻¹ by positivity)
  rwa [show 2*σ⁻¹*(σ/2*onScaleTime k^2) = onScaleTime k^2 by field_simp,
    mul_assoc] at h

/-- The supersolution lies above the exact BTR envelope and below
a smaller version of the completed rectangle upper envelope. -/
def tallAirySupersolutionBand (n k : ℕ) (B : ℝ) : Set Ensemble :=
  {X | ∀ i < n, ∀ t ∈ onScaleInterval k 4,
    B*onScaleTime k^2-B⁻¹*onScaleRankHeight i ≤ X i t ∧
      X i t ≤ 147*B^3*onScaleTime k^2-B⁻¹*onScaleRankHeight i}

theorem isClosed_tallAirySupersolutionBand (n k : ℕ) (B : ℝ) :
    IsClosed (tallAirySupersolutionBand n k B) := by
  let S := onScaleInterval k 4
  let F (i : Fin n) (t : S) : Set Ensemble :=
    {X | B*onScaleTime k^2-B⁻¹*onScaleRankHeight i.val ≤ X i.val t ∧
      X i.val t ≤ 147*B^3*onScaleTime k^2-B⁻¹*onScaleRankHeight i.val}
  have he : tallAirySupersolutionBand n k B = ⋂ i : Fin n, ⋂ t : S, F i t := by
    ext X
    simp only [tallAirySupersolutionBand,mem_setOf_eq,mem_iInter,F]
    exact ⟨fun h i t => h i i.isLt t t.2,fun h i hi t ht => h ⟨i,hi⟩ ⟨t,ht⟩⟩
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro t
  have h : Continuous (fun X : Ensemble => X i.val t) :=
    (continuous_eval_const (x := (t:ℝ))).comp (continuous_apply i.val)
  exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)

/-- The shifted comparison law and its all-rank all-time band. -/
theorem eventually_tallAirySupersolution_exponential
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    : ∃ c > 0, ∀ (P : ℕ) {B : ℝ}, 1 ≤ B → ∀ᶠ k : ℕ in atTop, ∃ ν : ProbabilityMeasure Ensemble,
      HasBrownianGibbs 1 (ν : Measure Ensemble) ∧
      (ν : Measure Ensemble) (tallAirySupersolutionBand (P*k+1) k B)ᶜ ≤
        ENNReal.ofReal (Real.exp (-c*(Real.log (k:ℝ))^2)) := by
  obtain ⟨c,hc,hWindow⟩ := eventually_tallAiryReferenceBand_exponential hA hAG
  refine ⟨c,hc,?_⟩
  intro P B hB
  let σ := tallAiryDepth*B
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hσ : 0 < σ := mul_pos tallAiryDepth_pos hB'
  let D := 4*σ^2
  have hD : 0 ≤ D := by unfold D; positivity
  filter_upwards [hWindow P hD,eventually_tallAiryShiftError hσ,eventually_gt_atTop (0:ℕ)]
    with k hWindow hε hk
  let μ := (A : Measure Ensemble).map scaledParabolicAiry
  let T := onScaleTime k
  let ε := σ⁻¹*(Real.log (k:ℝ))^2
  let b := B*T^2+16*T^2*σ^3/Real.sqrt 2+ε
  let F := affineShift 0 b ∘ parabolicRescale σ
  have hT : 0 < T := onScaleTime_pos hk
  have hFm : Measurable F := (measurable_affineShift 0 b).comp (measurable_parabolicRescale σ)
  letI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  let ν : ProbabilityMeasure Ensemble := ⟨μ.map F,Measure.isProbabilityMeasure_map hFm.aemeasurable⟩
  refine ⟨ν,?_,?_⟩
  · change HasBrownianGibbs 1 (μ.map F)
    rw [← Measure.map_map (measurable_affineShift _ _) (measurable_parabolicRescale _)]
    exact (hAG.parabolic_rescale hσ).add_affine 0 b
  · let E := tallAiryReferenceBand (P*k+1) (max 1 (D*T)) ((Real.log (k:ℝ))^2)
    let Q := tallAirySupersolutionBand (P*k+1) k B
    have hGood : E ⊆ F ⁻¹' Q := by
      intro X hX i hi t ht
      have ht' : |t| ≤ 4*T := by
        exact abs_le.mpr ⟨by simpa [T,onScaleInterval,neg_mul] using ht.1,ht.2⟩
      have htime : σ^2*t ∈ Icc (-(max 1 (D*T))) (max 1 (D*T)) := by
        rw [mem_Icc,← abs_le]
        rw [abs_mul,abs_of_nonneg (sq_nonneg σ)]
        exact (mul_le_mul_of_nonneg_left ht' (sq_nonneg σ)).trans
          (by convert le_max_right 1 (D*T) using 1; dsimp [D]; ring)
      have hRes := abs_le.mp (hX i hi (σ^2*t) htime)
      have hRes₁ := mul_le_mul_of_nonneg_left hRes.1 (inv_nonneg.mpr hσ.le)
      have hRes₂ := mul_le_mul_of_nonneg_left hRes.2 (inv_nonneg.mpr hσ.le)
      have hP := rescale_airyReferenceHeight hB' i t
      change σ⁻¹*airyReferenceHeight i (σ^2*t) =
        -(σ^3*t^2/Real.sqrt 2)-B⁻¹*onScaleRankHeight i at hP
      rw [mul_sub,hP] at hRes₁ hRes₂
      have hParab : σ^3*t^2/Real.sqrt 2 ≤ 16*T^2*σ^3/Real.sqrt 2 := by
        have h₂ := pow_le_pow_left₀ (abs_nonneg t) ht' 2
        rw [sq_abs] at h₂
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        have hh := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hσ.le 3)
        nlinarith only [hh]
      have hNon : 0 ≤ σ^3*t^2/Real.sqrt 2 := by positivity
      have hC' : 16*σ^3/Real.sqrt 2 ≤ 144*B^3 := by
        have hPi := Real.pi_lt_four
        have hEq : 16*σ^3/Real.sqrt 2 = (16*tallAiryDepth^3/Real.sqrt 2)*B^3 := by
          dsimp [σ]
          rw [mul_pow]
          ring
        rw [hEq,tallAiryDepth_cube]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB'.le 3)
        have hSq := pow_le_pow_left₀ Real.pi_pos.le hPi.le 2
        linarith only [hSq]
      have hScale : 16*T^2*σ^3/Real.sqrt 2 ≤ 144*B^3*T^2 := by
        have h := mul_le_mul_of_nonneg_right hC' (sq_nonneg T)
        rwa [show 16*σ^3/Real.sqrt 2*T^2 = 16*T^2*σ^3/Real.sqrt 2 by ring] at h
      have hB₃ := one_le_pow₀ hB (n := 3)
      have hL := mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by decide : (3:ℕ) ≠ 0)) (sq_nonneg T)
      have hOne := mul_le_mul_of_nonneg_right hB₃ (sq_nonneg T)
      change 2*ε ≤ T^2 at hε
      change σ⁻¹*X i (σ^2*t) - (-(σ^3*t^2/Real.sqrt 2)-B⁻¹*onScaleRankHeight i) ≤ ε at hRes₂
      change B*T^2-B⁻¹*onScaleRankHeight i ≤ affineShift 0 b (parabolicRescale σ X) i t ∧
        affineShift 0 b (parabolicRescale σ X) i t ≤ 147*B^3*T^2-B⁻¹*onScaleRankHeight i
      simp only [affineShift_apply,parabolicRescale_apply,zero_mul,zero_add]
      dsimp [b]
      constructor
      · nlinarith only [hRes₁,hParab]
      · nlinarith only [hRes₂,hScale,hL,hOne,hε,hNon,mul_nonneg (pow_nonneg hB'.le 3) (sq_nonneg T)]
    change μ.map F Qᶜ ≤ _
    rw [Measure.map_apply hFm ((isClosed_tallAirySupersolutionBand _ _ _).measurableSet.compl)]
    exact (measure_mono (compl_subset_compl.mpr hGood)).trans hWindow

theorem eventually_tallAirySupersolution
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (P : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop, ∃ ν : ProbabilityMeasure Ensemble,
      HasBrownianGibbs 1 (ν : Measure Ensemble) ∧
      (ν : Measure Ensemble) (tallAirySupersolutionBand (P*k+1) k B)ᶜ ≤
        ENNReal.ofReal (C/(k:ℝ)^3) := by
  obtain ⟨c,hc,h⟩ := eventually_tallAirySupersolution_exponential hA hAG
  refine ⟨1,zero_lt_one,?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h P hB,hLog.eventually_ge_atTop (3/c),eventually_ge_atTop (1:ℕ)] with k hk hcut hk₁
  obtain ⟨ν,hν,hBand⟩ := hk
  refine ⟨ν,hν,hBand.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk₁
  have hR : 3 ≤ Real.log (k:ℝ)*c := (div_le_iff₀ hc).mp hcut
  have hExp := Real.exp_le_exp.mpr
    (show -c*(Real.log (k:ℝ))^2 ≤ -(3*Real.log (k:ℝ)) by
      nlinarith only [mul_nonneg (Real.log_nonneg (show (1:ℝ) ≤ (k:ℝ) by exact_mod_cast hk₁)) (sub_nonneg.mpr hR)])
  rw [Real.exp_neg,show (3:ℝ)*Real.log (k:ℝ) = (3:ℕ)*Real.log (k:ℝ) from rfl,
    Real.exp_nat_mul,Real.exp_log hk',← one_div] at hExp
  exact hExp

end

end AggarwalHuang
