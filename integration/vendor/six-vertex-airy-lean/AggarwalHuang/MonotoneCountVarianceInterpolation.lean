import AHMeasureCompat
import AggarwalHuang.FiniteCountVarianceWindowComparison
import AggarwalHuang.DysonCountWeakContinuity

/-!
# Variance interpolation between monotone counts

Ordering controls an intermediate count by its two neighboring counts
and the gap between their deterministic targets. Endpoint variances and
mean errors therefore bound the entire interval of thresholds.
-/
namespace AggarwalHuang
open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
noncomputable section

theorem abs_sub_le_of_monotone_bracket {xL xM xH cL cM cH g : ℝ}
    (hxLM : xL ≤ xM) (hxMH : xM ≤ xH) (hcLM : cL ≤ cM) (hcMH : cM ≤ cH)
    (hGap : cH-cL ≤ g) :
    |xM-cM| ≤ |xL-cL|+|xH-cH|+g := by
  apply abs_le.mpr
  constructor
  · linarith only [hxLM,hcMH,hGap,neg_abs_le (xL-cL),abs_nonneg (xH-cH)]
  · linarith only [hxMH,hcLM,hGap,le_abs_self (xH-cH),abs_nonneg (xL-cL)]

theorem sq_sub_le_three_of_monotone_bracket {xL xM xH cL cM cH g : ℝ}
    (hxLM : xL ≤ xM) (hxMH : xM ≤ xH) (hcLM : cL ≤ cM) (hcMH : cM ≤ cH)
    (hGap : cH-cL ≤ g) :
    (xM-cM)^2 ≤ 3*((xL-cL)^2+(xH-cH)^2+g^2) := by
  have hg : 0 ≤ g := (sub_nonneg.mpr (hcLM.trans hcMH)).trans hGap
  have hAbs := abs_sub_le_of_monotone_bracket hxLM hxMH hcLM hcMH hGap
  have hSquare := (sq_le_sq₀ (abs_nonneg (xM-cM))
    (by positivity : 0 ≤ |xL-cL|+|xH-cH|+g)).mpr hAbs
  rw [sq_abs] at hSquare
  have h₁ := sq_nonneg (|xL-cL|-|xH-cH|)
  have h₂ := sq_nonneg (|xL-cL|-g)
  have h₃ := sq_nonneg (|xH-cH|-g)
  nlinarith only [hSquare,h₁,h₂,h₃,sq_abs (xL-cL),sq_abs (xH-cH)]

section General
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integral_sq_sub_constant_eq_variance_add_sq_bias {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (c : ℝ) :
    (∫ ω,(X ω-c)^2 ∂μ)=variance X μ+((∫ ω,X ω ∂μ)-c)^2 := by
  have h := variance_eq_sub (hX.sub (memLp_const c))
  change variance (fun ω => X ω-c) μ=
    (∫ ω,(X ω-c)^2 ∂μ)-(∫ ω,X ω-c ∂μ)^2 at h
  rw [variance_sub_const hX.aestronglyMeasurable c,
    integral_sub (hX.integrable (by norm_num)) (integrable_const c),integral_const] at h
  simp only [measureReal_univ_eq_one,one_smul] at h
  linarith only [h]

/-- L² variables bracketed almost everywhere inherit a variance bound
from the two endpoint variables and their deterministic target gap. -/
theorem variance_le_of_monotone_bracket {Xlow Xmid Xhigh : Ω → ℝ} {cLow cMid cHigh g : ℝ}
    (hLow : MemLp Xlow 2 μ) (hMid : MemLp Xmid 2 μ) (hHigh : MemLp Xhigh 2 μ)
    (hLM : Xlow ≤ᵐ[μ] Xmid) (hMH : Xmid ≤ᵐ[μ] Xhigh)
    (hcLM : cLow ≤ cMid) (hcMH : cMid ≤ cHigh) (hGap : cHigh-cLow ≤ g) :
    variance Xmid μ ≤ 3*(variance Xlow μ+variance Xhigh μ+
      ((∫ ω,Xlow ω ∂μ)-cLow)^2+((∫ ω,Xhigh ω ∂μ)-cHigh)^2+g^2) := by
  let L (ω : Ω) := (Xlow ω-cLow)^2
  let M (ω : Ω) := (Xmid ω-cMid)^2
  let H (ω : Ω) := (Xhigh ω-cHigh)^2
  have hLI : Integrable L μ := by
    simpa only [L,pow_two,Pi.mul_def,Pi.sub_def] using (hLow.sub (memLp_const cLow)).integrable_mul (hLow.sub (memLp_const cLow))
  have hMI : Integrable M μ := by
    simpa only [M,pow_two,Pi.mul_def,Pi.sub_def] using (hMid.sub (memLp_const cMid)).integrable_mul (hMid.sub (memLp_const cMid))
  have hHI : Integrable H μ := by
    simpa only [H,pow_two,Pi.mul_def,Pi.sub_def] using (hHigh.sub (memLp_const cHigh)).integrable_mul (hHigh.sub (memLp_const cHigh))
  have hDom : M ≤ᵐ[μ] (fun ω => 3*(L ω+H ω+g^2)) := by
    filter_upwards [hLM,hMH] with ω hL hH
    exact sq_sub_le_three_of_monotone_bracket hL hH hcLM hcMH hGap
  have hDInt : Integrable (fun ω => 3*(L ω+H ω+g^2)) μ :=
    ((hLI.add hHI).add (integrable_const _)).const_mul 3
  have hVar : variance Xmid μ ≤ ∫ ω,M ω ∂μ := by
    have h := variance_le_expectation_sq (hMid.sub (memLp_const cMid)).aestronglyMeasurable
    change variance (fun ω => Xmid ω-cMid) μ ≤ ∫ ω,(Xmid ω-cMid)^2 ∂μ at h
    rwa [variance_sub_const hMid.aestronglyMeasurable cMid] at h
  have hBound := integral_mono_ae hMI hDInt hDom
  have hLH : Integrable (fun ω => L ω+H ω) μ := hLI.add hHI
  have hSumEq : (∫ ω,L ω+H ω+g^2 ∂μ)=(∫ ω,L ω ∂μ)+(∫ ω,H ω ∂μ)+g^2 := by
    rw [integral_add hLH (integrable_const _),integral_add hLI hHI,integral_const]
    simp only [measureReal_univ_eq_one,one_smul]
  rw [integral_const_mul,hSumEq] at hBound
  have hLEq := integral_sq_sub_constant_eq_variance_add_sq_bias μ hLow cLow
  have hHEq := integral_sq_sub_constant_eq_variance_add_sq_bias μ hHigh cHigh
  change (∫ ω,L ω ∂μ)=_ at hLEq
  change (∫ ω,H ω ∂μ)=_ at hHEq
  rw [hLEq,hHEq] at hBound
  exact hVar.trans (by nlinarith only [hBound])

/-- A common endpoint variance and mean-error bound, with target gap
at most one, applies also when an endpoint variable is constant. -/
theorem variance_le_of_monotone_bracket_common_bounds {Xlow Xmid Xhigh : Ω → ℝ}
    {cLow cHigh V E : ℝ}
    (hLow : MemLp Xlow 2 μ) (hMid : MemLp Xmid 2 μ) (hHigh : MemLp Xhigh 2 μ)
    (hLM : Xlow ≤ᵐ[μ] Xmid) (hMH : Xmid ≤ᵐ[μ] Xhigh)
    (hcLH : cLow ≤ cHigh) (hGap : cHigh-cLow ≤ 1)
    (hLowVar : variance Xlow μ ≤ V) (hHighVar : variance Xhigh μ ≤ V)
    (hLowMean : |(∫ ω,Xlow ω ∂μ)-cLow| ≤ E)
    (hHighMean : |(∫ ω,Xhigh ω ∂μ)-cHigh| ≤ E) :
    variance Xmid μ ≤ 6*V+6*E^2+3 := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hLowMean
  have hLowSq := (sq_le_sq₀ (abs_nonneg _) hE).mpr hLowMean
  have hHighSq := (sq_le_sq₀ (abs_nonneg _) hE).mpr hHighMean
  rw [sq_abs] at hLowSq hHighSq
  have h := variance_le_of_monotone_bracket μ hLow hMid hHigh hLM hMH le_rfl hcLH hGap
  norm_num only [one_pow] at h
  nlinarith only [h,hLowVar,hHighVar,hLowSq,hHighSq]

end General

/-- This count comparison holds for every finite-particle probability
law and every pair of surrounding thresholds. -/
theorem variance_gueCountAbove_between_thresholds_le {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {a s b cLow cHigh g : ℝ} (hAs : a ≤ s) (hSb : s ≤ b)
    (hcLH : cLow ≤ cHigh) (hGap : cHigh-cLow ≤ g) :
    variance (fun y => (gueCountAbove s y:ℝ)) μ ≤
      3*(variance (fun y => (gueCountAbove b y:ℝ)) μ+
        variance (fun y => (gueCountAbove a y:ℝ)) μ+
        ((∫ y,(gueCountAbove b y:ℝ) ∂μ)-cLow)^2+
        ((∫ y,(gueCountAbove a y:ℝ) ∂μ)-cHigh)^2+g^2) := by
  have hLp (q : ℝ) : MemLp (fun y => (gueCountAbove q y:ℝ)) 2 μ := by
    simpa only [dysonCountIn_Ioi] using memLp_real_dysonCountIn μ (measurableSet_Ioi (a := q))
  have hMon (r q : ℝ) (hrq : r ≤ q) (y : Fin n → ℝ) :
      (gueCountAbove q y:ℝ) ≤ (gueCountAbove r y:ℝ) := by
    have h := dysonCountIn_mono_set (show Ioi q ⊆ Ioi r from fun _ h => hrq.trans_lt h) y
    simp only [dysonCountIn_Ioi] at h
    exact_mod_cast h
  exact variance_le_of_monotone_bracket μ (hLp b) (hLp s) (hLp a)
    (ae_of_all _ (hMon s b hSb)) (ae_of_all _ (hMon a s hAs)) le_rfl hcLH hGap

/-- Adjacent targets at distance at most one turn common endpoint
variance and mean-error estimates into an all-intermediate-threshold bound. -/
theorem variance_gueCountAbove_between_thresholds_le_of_common_bounds {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {a s b cLow cHigh V E : ℝ} (hAs : a ≤ s) (hSb : s ≤ b)
    (hcLH : cLow ≤ cHigh) (hGap : cHigh-cLow ≤ 1)
    (hLowVar : variance (fun y => (gueCountAbove b y:ℝ)) μ ≤ V)
    (hHighVar : variance (fun y => (gueCountAbove a y:ℝ)) μ ≤ V)
    (hLowMean : |(∫ y,(gueCountAbove b y:ℝ) ∂μ)-cLow| ≤ E)
    (hHighMean : |(∫ y,(gueCountAbove a y:ℝ) ∂μ)-cHigh| ≤ E) :
    variance (fun y => (gueCountAbove s y:ℝ)) μ ≤ 6*V+6*E^2+3 := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hLowMean
  have hLowSq := (sq_le_sq₀ (abs_nonneg _) hE).mpr hLowMean
  have hHighSq := (sq_le_sq₀ (abs_nonneg _) hE).mpr hHighMean
  rw [sq_abs] at hLowSq hHighSq
  have h := variance_gueCountAbove_between_thresholds_le μ hAs hSb hcLH hGap
  norm_num only [one_pow] at h
  nlinarith only [h,hLowVar,hHighVar,hLowSq,hHighSq]

/-- Native Dyson counts, including repeated starting coordinates. -/
theorem closedDysonCountVariance_between_thresholds_le {n : ℕ}
    {t : ℝ} (ht : 0 < t) (x : closedChamber n)
    {a s b cLow cHigh g : ℝ} (hAs : a ≤ s) (hSb : s ≤ b)
    (hcLH : cLow ≤ cHigh) (hGap : cHigh-cLow ≤ g) :
    closedDysonCountVariance t x s ≤ 3*(closedDysonCountVariance t x b+
      closedDysonCountVariance t x a+(closedDysonCountMean t x b-cLow)^2+
        (closedDysonCountMean t x a-cHigh)^2+g^2) := by
  letI := dysonMotionMeasure_isProbability ht x
  exact variance_gueCountAbove_between_thresholds_le (dysonMotionMeasure t x) hAs hSb hcLH hGap

/-- The common-cap interpolation in the native closed-source notation. -/
theorem closedDysonCountVariance_between_thresholds_le_of_common_bounds {n : ℕ}
    {t : ℝ} (ht : 0 < t) (x : closedChamber n)
    {a s b cLow cHigh V E : ℝ} (hAs : a ≤ s) (hSb : s ≤ b)
    (hcLH : cLow ≤ cHigh) (hGap : cHigh-cLow ≤ 1)
    (hLowVar : closedDysonCountVariance t x b ≤ V)
    (hHighVar : closedDysonCountVariance t x a ≤ V)
    (hLowMean : |closedDysonCountMean t x b-cLow| ≤ E)
    (hHighMean : |closedDysonCountMean t x a-cHigh| ≤ E) :
    closedDysonCountVariance t x s ≤ 6*V+6*E^2+3 := by
  letI := dysonMotionMeasure_isProbability ht x
  exact variance_gueCountAbove_between_thresholds_le_of_common_bounds (dysonMotionMeasure t x)
    hAs hSb hcLH hGap hLowVar hHighVar hLowMean hHighMean

end
end AggarwalHuang
