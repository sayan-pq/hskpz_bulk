module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaDensity
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaFourierLimit
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Uniform local central limit theorem for the free log-gamma walk -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped FourierTransform ComplexConjugate ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem fourier_realDensity_eq_charFun (μ : Measure ℝ) {f : ℝ → ℝ}
    (mF : Measurable f) (hF : ∀ x, 0 ≤ f x) (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (u : ℝ) :
    𝓕 (fun x : ℝ => (f x:ℂ)) u = charFun μ (-2*π*u) := by
  rw [Real.fourier_real_eq_integral_exp_smul,charFun_apply_real,hμ,
    integral_withDensity_eq_integral_toReal_smul mF.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  rw [ENNReal.toReal_ofReal (hF x),smul_eq_mul,Complex.real_smul]
  rw [mul_comm ((f x:ℝ):ℂ)]
  congr 2
  push_cast
  ring

/-- The paired transition density has exactly the Fourier transform used
in the local-limit estimate. -/
theorem fourier_freeLogGammaPairsDensity {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    𝓕 (fun x : ℝ => (freeLogGammaPairsDensity a m x:ℂ)) = freeLogGammaFourier a m := by
  funext u
  rw [fourier_realDensity_eq_charFun _ (continuous_freeLogGammaPairsDensity ha m).measurable
    (freeLogGammaPairsDensity_nonneg ha m) (freeLogGammaPairs_eq_withDensity ha hm),
    show -2*π*u = -(2*π*u) by ring,charFun_neg,charFun_freeLogGammaPairs ha,Complex.conj_ofReal]
  rfl

/-- Fourier inversion identifies the pair density pointwise. -/
theorem inverse_fourier_freeLogGammaFourier {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    𝓕⁻ (freeLogGammaFourier a m) = fun x => (freeLogGammaPairsDensity a m x:ℂ) := by
  rw [← fourier_freeLogGammaPairsDensity ha hm]
  apply Continuous.fourierInv_fourier_eq
  · exact Complex.continuous_ofReal.comp (continuous_freeLogGammaPairsDensity ha m)
  · exact (integrable_freeLogGammaPairsDensity ha hm).ofReal
  · rw [fourier_freeLogGammaPairsDensity ha hm]
    exact integrable_freeLogGammaFourier ha hm

/-- The Gaussian transform has the standard heat-kernel density at
variance `d`. -/
theorem inverse_fourier_freeLogGammaGaussianFourier {d : ℝ} (hd : 0 < d) :
    𝓕⁻ (freeLogGammaGaussianFourier d) = fun x : ℝ => (gaussianPDFReal 0 ⟨d,hd.le⟩ x:ℂ) := by
  let v : ℝ≥0 := ⟨d,hd.le⟩
  have hv : v ≠ 0 := by change (⟨d,hd.le⟩ : ℝ≥0) ≠ 0; exact ne_of_gt hd
  let f (x : ℝ) := gaussianPDFReal 0 v x
  have hCont : Continuous f := by
    unfold f gaussianPDFReal
    fun_prop
  have hF : 𝓕 (fun x : ℝ => (f x:ℂ)) = freeLogGammaGaussianFourier d := by
    funext u
    rw [fourier_realDensity_eq_charFun _ hCont.measurable (fun _ => gaussianPDFReal_nonneg _ _ _)
      (gaussianReal_of_var_ne_zero 0 hv),charFun_gaussianReal]
    unfold freeLogGammaGaussianFourier
    rw [Complex.ofReal_exp]
    congr 1
    change ↑(-2*π*u) * (0:ℂ) * _ - (d:ℂ) * ↑(-2*π*u)^2 / 2 = _
    push_cast
    ring
  rw [← hF]
  apply Continuous.fourierInv_fourier_eq (Complex.continuous_ofReal.comp hCont)
    (integrable_gaussianPDFReal 0 v).ofReal
  change Integrable (𝓕 (fun x : ℝ => (f x:ℂ)))
  rw [hF]
  exact integrable_freeLogGammaGaussianFourier hd

/-- Uniform local CLT for paired transition densities, with the exact
variance in the spatial mesh normalization. -/
theorem eventually_freeLogGammaPairsDensity_gaussian_uniform {J : Type*} {l : Filter J}
    [l.IsCountablyGenerated] (a : J → ℝ) (m : J → ℕ) (ha : Tendsto a l atTop)
    {d : ℝ} (hd : 0 < d) (hm : Tendsto (fun j => (m j:ℝ)/a j) l (𝓝 (d/2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ z : ℝ,
      |freeLogGammaPairsDensity (a j) (m j) z-gaussianPDFReal 0 ⟨d,hd.le⟩ z| < ε := by
  intro ε hε
  have hp := hm.eventually_const_lt (show 0 < d/2 by positivity)
  filter_upwards [eventually_freeLogGammaFourier_inverse_uniform a m ha hd hm ε hε,
    ha.eventually_gt_atTop (0:ℝ),hp] with j hj hja hjm z
  have hm₀ : 0 < m j := Nat.cast_pos.mp ((div_pos_iff_of_pos_right hja).mp hjm)
  have h := hj z
  rw [inverse_fourier_freeLogGammaFourier hja hm₀,inverse_fourier_freeLogGammaGaussianFourier hd,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

end HalfSpaceKPZ.Polymer
