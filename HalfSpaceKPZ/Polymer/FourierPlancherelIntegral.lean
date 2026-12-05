module

public import Mathlib.Analysis.Fourier.LpSpace

/-! # Plancherel for the classical Fourier integral on the real line -/

public section

open MeasureTheory Filter Real
open scoped FourierTransform SchwartzMap ContDiff InnerProductSpace

namespace HalfSpaceKPZ.Polymer

theorem continuous_fourier_of_integrable {f : ℝ → ℂ} (h : Integrable f) : Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h)]
  exact (Real.Lp.fourierTransform _).continuous

private theorem integral_fourier_mul_comm {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (L := innerₗ ℝ)
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf hg
  rw [flip_innerₗ] at h
  exact h

/-- On integrable square-integrable functions the classical Fourier integral
is a representative of the `L²` Fourier transform. -/
theorem ae_fourier_integral_eq_Lp {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    𝓕 f =ᵐ[volume] ((𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (h₂.toLp f)
  apply ae_eq_of_integral_contDiff_smul_eq (continuous_fourier_of_integrable h₁).locallyIntegrable
    ((MeasureTheory.Lp.memLp F).locallyIntegrable (by norm_num))
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hgc'.toSchwartzMap hg'
  have hDist := congrArg (fun D : 𝓢'(ℝ,ℂ) ↦ D G) (MeasureTheory.Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  change (𝓕 (↑(h₂.toLp f) : 𝓢'(ℝ,ℂ))) G = (↑F : 𝓢'(ℝ,ℂ)) G at hDist
  rw [TemperedDistribution.fourier_apply,MeasureTheory.Lp.toTemperedDistribution_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply] at hDist
  rw [← show (∫ x, G x • F x) = ∫ x, g x • F x by simp [G,Complex.real_smul]]
  rw [← hDist, integral_congr_ae (h₂.coeFn_toLp.mono fun x hx ↦ congrArg (fun z ↦ 𝓕 G x • z) hx)]
  have hSwap := integral_fourier_mul_comm (G.integrable (μ := volume)) h₁
  have hG (x : ℝ) : G x = (g x : ℂ) := rfl
  have hF (x : ℝ) : 𝓕 (G : ℝ → ℂ) x = 𝓕 G x := rfl
  simpa only [Complex.real_smul,smul_eq_mul,hG,hF] using hSwap.symm

private theorem complexLp_norm_sq {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
  rw [integral_ofReal,RCLike.ofReal_re]

theorem memLp_fourier_integral {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) : MemLp (𝓕 f) 2 := by
  exact (Lp.memLp (𝓕 (h₂.toLp f))).ae_eq (ae_fourier_integral_eq_Lp h₁ h₂).symm

/-- The classical Fourier integral preserves the integral of the squared norm. -/
theorem integral_norm_sq_fourier_eq {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have hf := (ae_fourier_integral_eq_Lp h₁ h₂).mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) hx
  have hg := h₂.coeFn_toLp.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) hx
  rw [integral_congr_ae hf,← complexLp_norm_sq,Lp.norm_fourier_eq,complexLp_norm_sq,integral_congr_ae hg]

/-- Inserting the Fourier transform of an integrable function as a factor
amounts to integrating over translations of the original frequency. -/
theorem fourier_mul_fourier_eq_integral {w g : ℝ → ℂ} (hw : Integrable w) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun ξ ↦ w ξ * 𝓕 g ξ) x = ∫ u, g u * 𝓕 w (x+u) := by
  let wₓ (ξ : ℝ) := Complex.exp ((↑(-2*π*ξ*x):ℂ)*Complex.I) * w ξ
  have hmod : Integrable wₓ := by
    have hc : Continuous (fun ξ : ℝ ↦ Complex.exp ((↑(-2*π*ξ*x):ℂ)*Complex.I)) := by fun_prop
    refine hw.norm.mono' (hc.measurable.aestronglyMeasurable.mul hw.aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ ?_)
    simp [wₓ,Complex.norm_exp]
  have he (u : ℝ) : 𝓕 wₓ u = 𝓕 w (x+u) := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    unfold wₓ
    rw [smul_eq_mul,smul_eq_mul,← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ ξ, 𝓕 g ξ * wₓ ξ := by
      apply integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      unfold wₓ
      rw [smul_eq_mul,mul_comm (𝓕 g ξ),← mul_assoc]
    _ = ∫ u, g u * 𝓕 wₓ u := integral_fourier_mul_comm hg hmod
    _ = _ := by simp only [he]

end HalfSpaceKPZ.Polymer
