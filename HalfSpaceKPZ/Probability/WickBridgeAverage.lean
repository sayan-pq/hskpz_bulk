module

public import HalfSpaceKPZ.Probability.WickChaos
public import HalfSpaceKPZ.Probability.L2Versions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Positive Bochner averages of Wick weights -/

noncomputable section

public section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace HalfSpaceKPZ

/-- A uniformly bounded family of tests has a Bochner-integrable family of
Wick exponentials under any finite bridge law. -/
theorem integrable_whiteNoiseWickExpL2_comp {D : Type*} [MeasurableSpace D] {ν : Measure D}
    [IsFiniteMeasure ν] {f : D → NoiseTests} (hf : StronglyMeasurable f)
    {C : ℝ} (hBound : ∀ᵐ d ∂ν, ‖f d‖ ≤ C) :
    Integrable (fun d ↦ whiteNoiseWickExpL2 (f d)) ν := by
  apply (integrable_const (Real.exp (C^2))).mono'
    (continuous_whiteNoiseWickExpL2.comp_stronglyMeasurable hf).aestronglyMeasurable
  filter_upwards [hBound] with d hd
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
  rw [norm_sq_whiteNoiseWickExpL2]
  have h1 := Real.exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  have h2 : 1 ≤ Real.exp (C^2) := Real.one_le_exp (sq_nonneg _)
  exact h1.trans (by rw [pow_two (Real.exp (C^2))]; exact le_mul_of_one_le_right (Real.exp_nonneg _) h2)

/-- A probability mixture of integrable Wick weights is strictly positive
almost surely. The representative is integrated in the bridge variable. -/
theorem ae_pos_integral_whiteNoiseWickExpL2 {D : Type*} [MeasurableSpace D] {ν : Measure D}
    [IsProbabilityMeasure ν] {f : D → NoiseTests}
    (hF : Integrable (fun d ↦ whiteNoiseWickExpL2 (f d)) ν)
    (hf : StronglyMeasurable f) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < (∫ d, whiteNoiseWickExpL2 (f d) ∂ν) ω := by
  obtain ⟨G,hG,hGa⟩ := exists_measurable_version_of_stronglyMeasurable_L2
    (continuous_whiteNoiseWickExpL2.comp_stronglyMeasurable hf)
  have hEq (d : D) : (fun ω ↦ G (d,ω)) =ᵐ[whiteNoiseLaw] whiteNoiseWickExp (f d) :=
    (hGa d).trans (coeFn_whiteNoiseWickExpL2 (f d))
  have hμ (d : D) : ∀ᵐ ω ∂whiteNoiseLaw, 0 < G (d,ω) :=
    (hEq d).mono fun ω h ↦ by
      change G (d,ω) = whiteNoiseWickExp (f d) ω at h
      rw [h]
      exact whiteNoiseWickExp_pos (f d) ω
  have hInt : Integrable G (ν.prod whiteNoiseLaw) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun d ↦ (integrable_whiteNoiseWickExp (f d)).congr (hEq d).symm,?_⟩
    have hNorm (d : D) : (∫ ω, ‖G (d,ω)‖ ∂whiteNoiseLaw) = 1 := by
      rw [← integral_whiteNoiseWickExp (f d)]
      exact integral_congr_ae ((hEq d).mono fun ω h ↦ by
        change G (d,ω) = whiteNoiseWickExp (f d) ω at h
        change ‖G (d,ω)‖ = _
        rw [h, Real.norm_of_nonneg (whiteNoiseWickExp_pos _ _).le])
    simp_rw [hNorm]
    exact integrable_const _
  have hPos : ∀ᵐ ω ∂whiteNoiseLaw, ∀ᵐ d ∂ν, 0 < G (d,ω) := by
    have hm : MeasurableSet {x : D × (NoiseTests → ℝ) | 0 < G x} := measurableSet_lt measurable_const hG
    exact (Measure.ae_ae_comm hm).mp (ae_of_all _ hμ)
  filter_upwards [coeFn_integral_L2_eq_integral_pointwise hG hGa hF, hInt.prod_left_ae, hPos]
    with ω hEqω hI hP
  rw [hEqω, integral_pos_iff_support_of_nonneg_ae (hP.mono fun _ h ↦ h.le) hI]
  have hu : Function.support (fun d ↦ G (d,ω)) =ᵐ[ν] univ :=
    hP.mono fun _ h ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ h.ne'⟩
  rw [measure_congr hu, measure_univ]
  exact zero_lt_one

/-- Extract the coefficient at one Wiener order as the adjoint of the
ordered Wiener isometry. -/
def orderedWienerCoefficient (n : ℕ) : Lp ℝ 2 whiteNoiseLaw →L[ℝ] OrderedWienerTests n :=
  (orderedWienerIntegral n).toContinuousLinearMap.adjoint

theorem orderedWienerCoefficient_whiteNoiseWickExpL2 (n : ℕ) (f : NoiseTests) :
    orderedWienerCoefficient n (whiteNoiseWickExpL2 f) = orderedWickTest f n := by
  apply ext_inner_right ℝ
  intro g
  rw [orderedWienerCoefficient, ContinuousLinearMap.adjoint_inner_left]
  exact inner_whiteNoiseWickExpL2_orderedWienerIntegral f n g

/-- The chaos coefficients of the Bochner average are the averages of the
ordered tensor tests of the individual bridge paths. -/
theorem orderedWienerCoefficient_integral_whiteNoiseWickExpL2
    {D : Type*} [MeasurableSpace D] {ν : Measure D} {f : D → NoiseTests}
    (hF : Integrable (fun d ↦ whiteNoiseWickExpL2 (f d)) ν) (n : ℕ) :
    orderedWienerCoefficient n (∫ d, whiteNoiseWickExpL2 (f d) ∂ν) = ∫ d, orderedWickTest (f d) n ∂ν := by
  rw [← (orderedWienerCoefficient n).integral_comp_comm hF]
  exact integral_congr_ae (ae_of_all _ fun d ↦ orderedWienerCoefficient_whiteNoiseWickExpL2 n (f d))

/-- The Wick expansion commutes with averaging a bounded family of tests. -/
theorem tsum_orderedWienerIntegral_integral_orderedWickTest
    {D : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν] {f : D → NoiseTests}
    (hf : StronglyMeasurable f) {C : ℝ} (hBound : ∀ᵐ d ∂ν, ‖f d‖ ≤ C) :
    (∑' n, orderedWienerIntegral n (∫ d, orderedWickTest (f d) n ∂ν)) =
      ∫ d, whiteNoiseWickExpL2 (f d) ∂ν := by
  have hI := integrable_whiteNoiseWickExpL2_comp hf hBound
  let F (n : ℕ) (d : D) := orderedWickTest (f d) n
  have hF (n : ℕ) : Integrable (F n) ν := by
    refine (((orderedWienerCoefficient n).integrable_comp hI)).congr ?_
    exact ae_of_all _ fun d ↦ orderedWienerCoefficient_whiteNoiseWickExpL2 n (f d)
  let G (n : ℕ) (d : D) := orderedWienerIntegral n (F n d)
  have hG (n : ℕ) : Integrable (G n) ν :=
    (orderedWienerIntegral n).toContinuousLinearMap.integrable_comp (hF n)
  let M (n : ℕ) := √((C^2) ^ n / (n.factorial : ℝ))
  have hM (n : ℕ) : ∀ᵐ d ∂ν, ‖G n d‖ ≤ M n := hBound.mono fun d hd ↦ by
    change ‖orderedWienerIntegral n (F n d)‖ ≤ _
    rw [LinearIsometry.norm_map, ← Real.sqrt_sq (norm_nonneg (F n d)),
      show ‖F n d‖^2 = (‖f d‖^2)^n / (n.factorial:ℝ) from norm_sq_orderedWickTest (f d) n]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hd 2) n) (by positivity))
  have hsum : Summable M := by
    let A (n : ℕ) := (4*C^2)^n / (n.factorial : ℝ)
    have hA : Summable A := Real.summable_pow_div_factorial _
    have hgeom : Summable (fun n : ℕ ↦ (1/2:ℝ)^n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hdom (n : ℕ) : ‖M n‖ ≤ (1/2:ℝ)^n + A n := by
      have hAn : 0 ≤ A n := by dsimp only [A]; positivity
      have he : √(A n) = (2:ℝ)^n * M n := by
        have h₂ : 0 ≤ (2:ℝ)^n * M n := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
        apply (sq_eq_sq₀ (Real.sqrt_nonneg (A n)) h₂).mp
        change √(A n)^2 = ((2:ℝ)^n * √((C^2)^n / (n.factorial:ℝ)))^2
        rw [Real.sq_sqrt hAn, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm n 2,
          pow_mul, ← mul_div_assoc, ← mul_pow]
        norm_num [A]
      have he' : M n = (1/2:ℝ)^n * √(A n) := by
        rw [he, ← mul_assoc, ← mul_pow]
        norm_num
      have hMn : 0 ≤ M n := Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg hMn, he']
      have hR : √(A n) ≤ 1 + A n := by nlinarith [Real.sq_sqrt hAn, sq_nonneg (√(A n) - 1)]
      calc
        _ ≤ (1/2:ℝ)^n * (1 + A n) := mul_le_mul_of_nonneg_left hR (by positivity)
        _ ≤ _ := by
          rw [mul_add, mul_one]
          have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          exact add_le_add_right (mul_le_of_le_one_left hAn hp) _
    exact (hgeom.add hA).of_norm_bounded hdom
  have hsumG : Summable (fun n ↦ ∫ d, ‖G n d‖ ∂ν) := by
    apply hsum.of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (integral_mono_ae (hG n).norm (integrable_const _) (hM n)).trans_eq
      (by rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul])
  calc
    _ = ∑' n, ∫ d, G n d ∂ν := tsum_congr fun n ↦
      ((orderedWienerIntegral n).toContinuousLinearMap.integral_comp_comm (hF n)).symm
    _ = ∫ d, ∑' n, G n d ∂ν := integral_tsum_of_summable_integral_norm hG hsumG
    _ = _ := integral_congr_ae (ae_of_all _ fun d ↦
      (hasSum_orderedWienerIntegral_orderedWickTest (f d)).tsum_eq)

/-- The inner product of two Bochner Wick averages is the integrated
exponential of the overlap of their deterministic tests. -/
theorem inner_integral_whiteNoiseWickExpL2
    {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] {ν : Measure D} {μ : Measure E}
    {f : D → NoiseTests} {g : E → NoiseTests}
    (hF : Integrable (fun d ↦ whiteNoiseWickExpL2 (f d)) ν)
    (hG : Integrable (fun e ↦ whiteNoiseWickExpL2 (g e)) μ) :
    ⟪∫ d, whiteNoiseWickExpL2 (f d) ∂ν, ∫ e, whiteNoiseWickExpL2 (g e) ∂μ⟫_ℝ =
      ∫ d, ∫ e, Real.exp ⟪f d,g e⟫_ℝ ∂μ ∂ν := by
  rw [real_inner_comm (∫ e, whiteNoiseWickExpL2 (g e) ∂μ)]
  let L := innerSL ℝ (∫ e, whiteNoiseWickExpL2 (g e) ∂μ)
  change L (∫ d, whiteNoiseWickExpL2 (f d) ∂ν) = _
  rw [← L.integral_comp_comm hF]
  apply integral_congr_ae
  refine ae_of_all _ fun d ↦ ?_
  change ⟪∫ e, whiteNoiseWickExpL2 (g e) ∂μ, whiteNoiseWickExpL2 (f d)⟫_ℝ = _
  rw [real_inner_comm (whiteNoiseWickExpL2 (f d))]
  let M := innerSL ℝ (whiteNoiseWickExpL2 (f d))
  change M (∫ e, whiteNoiseWickExpL2 (g e) ∂μ) = _
  rw [← M.integral_comp_comm hG]
  simp only [M, innerSL_apply_apply, inner_whiteNoiseWickExpL2]

end HalfSpaceKPZ
