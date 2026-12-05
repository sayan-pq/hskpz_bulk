module

public import HalfSpaceKPZ.Probability.PoissonCenteredMoments
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem

/-! # Gaussian limits for centered Poisson increments -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- The law of a Poisson count after centering and multiplying by a real
deterministic scale. -/
@[expose] def poissonCenteredLaw (r : ℝ≥0) (σ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(poissonMeasure r).map (fun j : ℕ ↦ σ*((j:ℝ)-(r:ℝ))),
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete :
      Measurable (fun j : ℕ ↦ σ*((j:ℝ)-(r:ℝ)))).aemeasurable).mpr inferInstance⟩

private theorem charFun_poissonCentered (r : ℝ≥0) (t : ℝ) :
    charFun ((poissonMeasure r).map (fun j : ℕ ↦ (j:ℝ)-(r:ℝ))) t =
      Complex.exp ((r:ℝ)*(Complex.exp (t*Complex.I)-1-t*Complex.I)) := by
  have he (n : ℕ) : Complex.exp ((((n:ℝ)-(r:ℝ))*t:ℝ)*Complex.I) =
      Complex.exp ((-(r:ℝ)*t:ℝ)*Complex.I) * Complex.exp (((n:ℝ)*t:ℝ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := charFun_map_cast_poissonMeasure r t
  rw [charFun_apply] at h
  simp only [Real.inner_apply] at h
  rw [integral_map (Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).aemeasurable
    ((show Continuous (fun x : ℝ ↦ Complex.exp ((x*t:ℝ)*Complex.I)) by fun_prop).aestronglyMeasurable)]
    at h
  rw [charFun_apply]
  simp only [Real.inner_apply]
  rw [integral_map (Measurable.of_discrete : Measurable (fun j : ℕ ↦ (j:ℝ)-(r:ℝ))).aemeasurable
    ((show Continuous (fun x : ℝ ↦ Complex.exp ((x*t:ℝ)*Complex.I)) by fun_prop).aestronglyMeasurable)]
  change (∫ n : ℕ, Complex.exp ((((n:ℝ)-(r:ℝ))*t:ℝ)*Complex.I) ∂poissonMeasure r) = _
  change (∫ n : ℕ, Complex.exp (((n:ℝ)*t:ℝ)*Complex.I) ∂poissonMeasure r) = _ at h
  simp_rw [he]
  rw [integral_const_mul,h,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The centered Poisson law at integer rate, scaled by inverse square
root of the rate, converges weakly to the standard Gaussian. -/
theorem tendsto_poissonCenteredLaw_standard :
    Tendsto (fun n : ℕ ↦ poissonCenteredLaw (n:ℝ≥0) (Real.sqrt (n:ℝ))⁻¹) atTop
      (𝓝 (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let X (j : ℕ) := (j:ℝ)-1
  have mX : AEMeasurable X (poissonMeasure 1) := Measurable.of_discrete.aemeasurable
  have h₀ : (∫ j, X j ∂poissonMeasure 1) = 0 := by
    simpa only [X,NNReal.coe_one] using integral_poisson_centered 1
  have h₁ : (∫ j, (X^2) j ∂poissonMeasure 1) = 1 := by
    simpa only [X,NNReal.coe_one,Pi.pow_apply] using integral_poisson_centered_pow_two 1
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have h := tendsto_charFun_inv_sqrt_mul_pow mX h₀ h₁ t
  change Tendsto _ atTop (𝓝 (charFun (gaussianReal 0 1) t))
  rw [show charFun (gaussianReal 0 1) t = Complex.exp (- (t:ℂ)^2/2) by
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero,zero_mul,mul_zero,zero_sub,neg_div]
    push_cast
    ring_nf]
  refine h.congr ?_
  intro n
  change _ = charFun ((poissonMeasure (n:ℝ≥0)).map
    (fun j : ℕ ↦ (Real.sqrt (n:ℝ))⁻¹*((j:ℝ)-((n:ℝ≥0):ℝ)))) t
  rw [charFun_map_mul_comp (Measurable.of_discrete : Measurable (fun j : ℕ ↦ (j:ℝ)-((n:ℝ≥0):ℝ))).aemeasurable]
  change (charFun ((poissonMeasure 1).map (fun j : ℕ ↦ (j:ℝ)-((1:ℝ≥0):ℝ)))
    ((Real.sqrt (n:ℝ))⁻¹*t))^n = _
  rw [charFun_poissonCentered,charFun_poissonCentered,← Complex.exp_natCast_mul]
  simp only [NNReal.coe_one,Complex.ofReal_one,one_mul,NNReal.coe_natCast,Complex.ofReal_natCast]

/-- An increment occupying `k N` microscopic bins has a Gaussian
diffusive limit whenever its macroscopic length converges to a
positive number. -/
theorem tendsto_poissonCenteredLaw_diffusive {k : ℕ → ℕ} {v : ℝ}
    (hv : 0 < v) (hk : Tendsto (fun N ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 v)) :
    Tendsto (fun N ↦ poissonCenteredLaw (k N:ℝ≥0) (Real.sqrt (N:ℝ))⁻¹) atTop
      (𝓝 (⟨gaussianReal 0 v.toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hkInf : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro z
    filter_upwards [hk.eventually_const_lt (half_lt_self hv),hN.eventually_ge_atTop ((z:ℝ)/(v/2)),
      eventually_gt_atTop (0:ℕ)] with N hRatio hLarge hN
    have h₁ := (lt_div_iff₀ (Nat.cast_pos.mpr hN)).mp hRatio
    have h₂ := (div_le_iff₀ (half_pos hv)).mp hLarge
    exact_mod_cast (show (z:ℝ) ≤ (k N:ℝ) by linarith)
  let d (N : ℕ) := Real.sqrt ((k N:ℝ)/(N:ℝ))
  have hd : Tendsto d atTop (𝓝 (Real.sqrt v)) := Real.continuous_sqrt.continuousAt.tendsto.comp hk
  have hMap := tendsto_probabilityMeasure_map_of_ae_varying_continuous
    (tendsto_poissonCenteredLaw_standard.comp hkInf)
    (fun (N : ℕ) (x : ℝ) ↦ d N*x) (fun x : ℝ ↦ Real.sqrt v*x)
    (fun n ↦ measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    (ae_of_all γ.toMeasure fun x ↦ (hd.comp tendsto_fst).mul tendsto_snd)
  have hγ : γ.map (fun x : ℝ ↦ Real.sqrt v*x) =
      (⟨gaussianReal 0 v.toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (gaussianReal 0 1).map (fun x ↦ Real.sqrt v*x) = gaussianReal 0 v.toNNReal
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero,mul_one,Real.sq_sqrt hv.le]
    exact congrArg (gaussianReal 0) (NNReal.eq ((Real.coe_toNNReal _ hv.le).symm))
  rw [hγ] at hMap
  apply hMap.congr'
  filter_upwards [hkInf.eventually_gt_atTop (0:ℕ),eventually_gt_atTop (0:ℕ)] with N hK hN
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change ((poissonMeasure (k N:ℝ≥0)).map
    (fun j : ℕ ↦ (Real.sqrt (k N:ℝ))⁻¹*((j:ℝ)-((k N:ℝ≥0):ℝ)))).map (fun x ↦ d N*x) = _
  rw [Measure.map_map (show Measurable (fun x : ℝ ↦ d N*x) by fun_prop) Measurable.of_discrete]
  change Measure.map _ (poissonMeasure (k N:ℝ≥0)) = Measure.map _ (poissonMeasure (k N:ℝ≥0))
  congr 1
  funext j
  change d N*((Real.sqrt (k N:ℝ))⁻¹*((j:ℝ)-((k N:ℝ≥0):ℝ))) =
    (Real.sqrt (N:ℝ))⁻¹*((j:ℝ)-((k N:ℝ≥0):ℝ))
  unfold d
  rw [Real.sqrt_div (Nat.cast_nonneg (k N))]
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)).ne',
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne']

end HalfSpaceKPZ
