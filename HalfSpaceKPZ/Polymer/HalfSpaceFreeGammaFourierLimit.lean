module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaAsymptotics
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # The integrable Fourier limit for free log-gamma transitions -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped FourierTransform Topology

namespace HalfSpaceKPZ.Polymer

/-- The characteristic function in Mathlib's Fourier normalization. -/
@[expose] def freeLogGammaFourier (a : ℝ) (m : ℕ) (u : ℝ) : ℂ :=
  (freeLogGammaPairCF a (2*π*u)^m : ℝ)

/-- The limiting Gaussian transform at variance `d`. -/
@[expose] def freeLogGammaGaussianFourier (d u : ℝ) : ℂ :=
  (exp (-d*(2*π*u)^2/2):ℝ)

private theorem continuous_freeLogGammaFourier {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Continuous (freeLogGammaFourier a m) := by
  have hc : Continuous (fun u : ℝ => (a:ℂ)+((2*π*u:ℝ):ℂ)*Complex.I) := by fun_prop
  have hG : Continuous (fun u : ℝ => Complex.Gamma ((a:ℂ)+((2*π*u:ℝ):ℂ)*Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    refine (Complex.continuousAt_Gamma _ (fun n h => ?_)).comp hc.continuousAt
    have he := congrArg Complex.re h
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact Complex.continuous_ofReal.comp (((hG.norm.div_const _).pow 2).pow m)

private theorem freeLogGammaFourier_norm_bound {a d : ℝ} (ha : 1 ≤ a) (hd : 0 < d)
    (m : ℕ) (hm : d/4 ≤ (m:ℝ)/a) (u : ℝ) :
    ‖freeLogGammaFourier a m u‖ ≤ (1+d/36*(2*π*u)^2)⁻¹ := by
  let j := ⌈a⌉₊
  have ha₀ : 0 < a := by linarith
  have hj₀ : a ≤ (j:ℝ) := Nat.le_ceil _
  have hj₁ : (j:ℝ) ≤ 2*a := (Nat.ceil_lt_add_one ha₀.le).le.trans (by linarith)
  have hm₀ : d/4*a ≤ (m:ℝ) := (le_div_iff₀ ha₀).mp hm
  have hR : d/36 ≤ (m:ℝ)*j/(a+j)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ d/36*(3*a)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith : a+(j:ℝ) ≤ 3*a) 2) (by positivity)
      _ = (d/4*a)*a := by ring
      _ ≤ _ := mul_le_mul hm₀ hj₀ ha₀.le (Nat.cast_nonneg _)
  rw [freeLogGammaFourier,Complex.norm_of_nonneg (pow_nonneg (freeLogGammaPairCF_nonneg _ _) _)]
  apply (freeLogGammaPairCF_pow_le_inv_quadratic ha₀ _ m j).trans
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by gcongr)

private theorem integrable_freeLogGammaFourier_envelope {d : ℝ} (hd : 0 < d) :
    Integrable (fun u : ℝ => (1+d/36*(2*π*u)^2)⁻¹) := by
  have hb : 0 < √(d/36)*(2*π) := by positivity
  apply (integrable_inv_one_add_mul_sq hb.ne').congr
  exact Eventually.of_forall fun u => by
    change (1+(√(d/36)*(2*π)*u)^2)⁻¹ = (1+d/36*(2*π*u)^2)⁻¹
    rw [show (√(d/36)*(2*π)*u)^2 = d/36*(2*π*u)^2 by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring]

private theorem integrable_norm_freeLogGammaGaussianFourier {d : ℝ} (hd : 0 < d) :
    Integrable (fun u => ‖freeLogGammaGaussianFourier d u‖) := by
  have hD : 0 < d*(2*π)^2/2 := by positivity
  apply (integrable_exp_neg_mul_sq hD).congr
  exact Eventually.of_forall fun u => by
    change exp (-(d*(2*π)^2/2)*u^2) = ‖freeLogGammaGaussianFourier d u‖
    rw [freeLogGammaGaussianFourier,Complex.norm_of_nonneg (Real.exp_nonneg _)]
    congr 1
    ring

theorem integrable_freeLogGammaGaussianFourier {d : ℝ} (hd : 0 < d) :
    Integrable (freeLogGammaGaussianFourier d) := by
  have hG : Continuous (freeLogGammaGaussianFourier d) := by unfold freeLogGammaGaussianFourier; fun_prop
  exact (integrable_norm_iff hG.aestronglyMeasurable).mp (integrable_norm_freeLogGammaGaussianFourier hd)

theorem integrable_freeLogGammaFourier {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    Integrable (freeLogGammaFourier a m) := by
  let d := 36*(m:ℝ)/(a+1)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hx : d/36 = (m:ℝ)/(a+1)^2 := by dsimp [d]; ring
  apply (integrable_freeLogGammaFourier_envelope hd).mono'
    (continuous_freeLogGammaFourier ha m).aestronglyMeasurable
  exact Eventually.of_forall fun u => by
    rw [freeLogGammaFourier,Complex.norm_of_nonneg (pow_nonneg (freeLogGammaPairCF_nonneg _ _) _),hx]
    simpa only [Nat.cast_one,mul_one] using freeLogGammaPairCF_pow_le_inv_quadratic ha (2*π*u) m 1

/-- The paired characteristic functions converge in `L¹` of the Fourier
variable on every positive macroscopic time interval. -/
theorem tendsto_integral_norm_freeLogGammaFourier_sub {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    (a : J → ℝ) (m : J → ℕ) (ha : Tendsto a l atTop) {d : ℝ} (hd : 0 < d)
    (hm : Tendsto (fun j => (m j:ℝ)/a j) l (𝓝 (d/2))) :
    Tendsto (fun j => ∫ u : ℝ, ‖freeLogGammaFourier (a j) (m j) u-freeLogGammaGaussianFourier d u‖)
      l (𝓝 0) := by
  let B (u : ℝ) := (1+d/36*(2*π*u)^2)⁻¹+‖freeLogGammaGaussianFourier d u‖
  have hi : Integrable B := (integrable_freeLogGammaFourier_envelope hd).add
    (integrable_norm_freeLogGammaGaussianFourier hd)
  have hG : Continuous (freeLogGammaGaussianFourier d) := by unfold freeLogGammaGaussianFourier; fun_prop
  have hge : ∀ᶠ j in l, d/4 ≤ (m j:ℝ)/a j :=
    (hm.eventually_const_lt (show d/4 < d/2 by linarith)).mono fun _ h => h.le
  rw [← integral_zero]
  apply tendsto_integral_filter_of_dominated_convergence B
  · filter_upwards [ha.eventually_ge_atTop 1] with j hj
    exact ((continuous_freeLogGammaFourier (by linarith) _).sub hG).norm.aestronglyMeasurable
  · filter_upwards [ha.eventually_ge_atTop 1,hge] with j hj hj'
    exact Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add_left (freeLogGammaFourier_norm_bound hj hd _ hj' u) _)
  · exact hi
  · exact Eventually.of_forall fun u => by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_freeLogGammaPairCF_pow a m ha hm (2*π*u))
      have he := (h.sub (tendsto_const_nhds (x := freeLogGammaGaussianFourier d u))).norm
      simpa only [Function.comp_def,sub_self,norm_zero,freeLogGammaFourier,freeLogGammaGaussianFourier] using he

/-- A single error bound applies to the inverse-Fourier transforms at all
locations, including bounded or unbounded moving endpoint differences. -/
theorem eventually_freeLogGammaFourier_inverse_uniform {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    (a : J → ℝ) (m : J → ℕ) (ha : Tendsto a l atTop) {d : ℝ} (hd : 0 < d)
    (hm : Tendsto (fun j => (m j:ℝ)/a j) l (𝓝 (d/2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ z : ℝ,
      ‖𝓕⁻ (freeLogGammaFourier (a j) (m j)) z-𝓕⁻ (freeLogGammaGaussianFourier d) z‖ < ε := by
  intro ε hε
  have hge : ∀ᶠ j in l, d/4 ≤ (m j:ℝ)/a j :=
    (hm.eventually_const_lt (show d/4 < d/2 by linarith)).mono fun _ h => h.le
  have hh := (tendsto_integral_norm_freeLogGammaFourier_sub a m ha hd hm).eventually_lt_const hε
  filter_upwards [hh,ha.eventually_ge_atTop 1,hge] with j hj hja hjm z
  have hi : Integrable (freeLogGammaFourier (a j) (m j)) := by
    apply (integrable_freeLogGammaFourier_envelope hd).mono'
      ((continuous_freeLogGammaFourier (by linarith) _).aestronglyMeasurable)
    exact Eventually.of_forall fun u => freeLogGammaFourier_norm_bound hja hd _ hjm u
  have hiG := integrable_freeLogGammaGaussianFourier hd
  let c (u : ℝ) := Complex.exp ((↑(-2*π*u*(-z)):ℂ)*Complex.I)
  have hc : Continuous c := by unfold c; fun_prop
  have hcf (f : ℝ → ℂ) (hf : Integrable f) : Integrable (fun u => c u • f u) :=
    hf.norm.mono' (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (Eventually.of_forall fun u => by
        change ‖c u • f u‖ ≤ ‖f u‖
        rw [norm_smul]
        simp [c,Complex.norm_exp])
  rw [show (𝓕⁻ (freeLogGammaFourier (a j) (m j)) z-𝓕⁻ (freeLogGammaGaussianFourier d) z) =
      𝓕⁻ (freeLogGammaFourier (a j) (m j)-freeLogGammaGaussianFourier d) z by
    simp only [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
    rw [← integral_sub (hcf _ hi) (hcf _ hiG)]
    apply integral_congr_ae (Eventually.of_forall fun u => ?_)
    rw [Pi.sub_apply,smul_sub]]
  rw [Real.fourierInv_eq_fourier_neg]
  exact (norm_fourier_le_integral_norm _ _).trans_lt hj

end HalfSpaceKPZ.Polymer
