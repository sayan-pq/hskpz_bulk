import AggarwalHuang.AiryDoubleContour
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Dominated convergence on the rescaled finite rays
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

private theorem integrableOn_exp_neg_cubic_add_linear {c : ℝ} (hc : 0 < c) (u : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-c*s^3+|u| * s)) (Ioi 0) := by
  let f (s : ℝ) := Real.exp (-c*s^3+|u| * s)
  let D := max 1 ((|u|+1)/c)
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hC : Continuous f := by unfold f; fun_prop
  have hMid : IntegrableOn f (Icc 0 D) := hC.continuousOn.integrableOn_compact isCompact_Icc
  have hTail : IntegrableOn f (Ici D) := by
    let μ := (volume : Measure ℝ).restrict (Ici D)
    change Integrable f μ
    have hDom : Integrable (fun s : ℝ => Real.exp (-1*s^2)) μ :=
      (integrable_exp_neg_mul_sq (b := (1:ℝ)) one_pos).integrableOn
    refine hDom.mono' hC.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with s hs
    have h1 : 1 ≤ s := (le_max_left _ _).trans hs
    have h2 : |u|+1 ≤ c*s := by
      have h := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hs)
      linarith only [h]
    have hPow := mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg s)
    have hLin : 0 ≤ |u| * (s^2-s) := by
      have hp := mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr h1)
      exact mul_nonneg (abs_nonneg _) (by nlinarith only [hp])
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
    nlinarith only [hPow,hLin]
  refine (hMid.union hTail).mono_set ?_
  intro s hs
  by_cases h : s ≤ D
  · exact Or.inl ⟨hs.le,h⟩
  · exact Or.inr (le_of_not_ge h)

def dysonLocalRayIntegral (r h : ℝ) (Φ : ℂ → ℂ) (B W : ℂ) : ℂ :=
  ∫ ξ in Ioc (0:ℝ) (r/h), B*Complex.exp (-Φ (-(B*(ξ:ℂ))))/(W+B*(ξ:ℂ))

theorem intervalIntegral_dysonLocalRay_eq {b r h : ℝ} (hr : 0 ≤ r) (hh : 0 < h)
    (Φ : ℂ → ℂ) (B W : ℂ) :
    (∫ s in b-r..b,
      let ξ := (b-s)/h
      B*Complex.exp (-Φ (-(B*(ξ:ℂ))))/((h:ℂ)*(W+B*(ξ:ℂ)))) =
      dysonLocalRayIntegral r h Φ B W := by
  let f (ξ : ℝ) := B*Complex.exp (-Φ (-(B*(ξ:ℂ))))/(W+B*(ξ:ℂ))
  have hPoint (s : ℝ) :
      (let ξ := (b-s)/h
       B*Complex.exp (-Φ (-(B*(ξ:ℂ))))/((h:ℂ)*(W+B*(ξ:ℂ)))) =
      (h:ℂ)⁻¹*f (b/h-h⁻¹*s) := by
    have he : b/h-h⁻¹*s = (b-s)/h := by ring
    dsimp only [f]
    rw [he,div_eq_mul_inv,mul_inv,div_eq_mul_inv]
    ring
  simp_rw [hPoint,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_mul f (inv_ne_zero hh.ne') (b/h),
    show b/h-h⁻¹*b = 0 by ring,show b/h-h⁻¹*(b-r) = r/h by ring,inv_inv,
    Complex.real_smul,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'),one_mul,
    intervalIntegral.integral_of_le (div_nonneg hr hh.le)]
  rfl

private theorem norm_dysonRayIntegrand_le (Φ : ℂ → ℂ) {B W : ℂ}
    (hB : 0 ≤ B.re) (hW : 0 < W.re) {c u ξ : ℝ} (hξ : 0 ≤ ξ)
    (hPhase : c*ξ^3+u*ξ ≤ (Φ (-(B*(ξ:ℂ)))).re) :
    ‖B*Complex.exp (-Φ (-(B*(ξ:ℂ))))/(W+B*(ξ:ℂ))‖ ≤
      (‖B‖/W.re)*Real.exp (-c*ξ^3+|u| * ξ) := by
  have hW' : W.re ≤ ‖W+B*(ξ:ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg hB hξ)
  have hU : -u ≤ |u| := by linarith [neg_abs_le u]
  have hE' : -(Φ (-(B*(ξ:ℂ)))).re ≤ -c*ξ^3+|u| * ξ := by
    linarith only [hPhase,mul_le_mul_of_nonneg_right hU hξ]
  rw [norm_div,norm_mul,Complex.norm_exp,Complex.neg_re,div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ ≤ (‖B‖*Real.exp (-c*ξ^3+|u| * ξ))*W.re⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE') (norm_nonneg _))
        (inv_anti₀ hW hW') (inv_nonneg.mpr (hW.le.trans hW')) (by positivity)
    _ = _ := by ring

theorem norm_dysonLocalRayIntegral_le {r h c : ℝ} (hc : 0 < c)
    (Φ : ℂ → ℂ) {B W : ℂ} (hB : 0 ≤ B.re) (hW : 0 < W.re) (u : ℝ)
    (hPhase : ∀ ξ ∈ Ioc (0:ℝ) (r/h), c*ξ^3+u*ξ ≤ (Φ (-(B*(ξ:ℂ)))).re) :
    ‖dysonLocalRayIntegral r h Φ B W‖ ≤
      (‖B‖/W.re)*∫ ξ in Ioi (0:ℝ), Real.exp (-c*ξ^3+|u| * ξ) := by
  let g (ξ : ℝ) := Real.exp (-c*ξ^3+|u| * ξ)
  let C := ‖B‖/W.re
  have hg : IntegrableOn g (Ioi 0) := integrableOn_exp_neg_cubic_add_linear hc u
  have hI : IntegrableOn (fun ξ => C*g ξ) (Ioc 0 (r/h)) :=
    (hg.mono_set Ioc_subset_Ioi_self).const_mul C
  have hBound : ∀ᵐ (ξ : ℝ) ∂(volume.restrict (Ioc (0:ℝ) (r/h))),
      ‖B*Complex.exp (-Φ (-(B*(ξ:ℂ))))/(W+B*(ξ:ℂ))‖ ≤ C*g ξ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with ξ hξ
    exact norm_dysonRayIntegrand_le Φ hB hW hξ.1.le (hPhase ξ hξ)
  have H := norm_integral_le_of_norm_le hI hBound
  rw [integral_const_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hg (ae_of_all _ fun _ => Real.exp_nonneg _)
      (ae_of_all _ fun _ hs => Ioc_subset_Ioi_self hs))
    (div_nonneg (norm_nonneg _) hW.le))

theorem tendsto_dysonLocalRayIntegral
    {h : ℕ → ℝ} (h₀ : ∀ n, 0 < h n) (hLim : Tendsto h atTop (𝓝 0))
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (Φ : ℕ → ℂ → ℂ) (ΦLimit : ℂ → ℂ) (hMeas : ∀ n, Measurable (Φ n))
    {B W : ℂ} (hB : 0 ≤ B.re) (hW : 0 < W.re) (u : ℝ)
    (hPoint : ∀ z : ℂ, Tendsto (fun n => Φ n z) atTop (𝓝 (ΦLimit z)))
    (hPhase : ∀ᶠ n in atTop, ∀ ξ ∈ Ioc (0:ℝ) (r/h n),
      c*ξ^3+u*ξ ≤ (Φ n (-(B*(ξ:ℂ)))).re) :
    Tendsto (fun n => dysonLocalRayIntegral r (h n) (Φ n) B W) atTop
      (𝓝 (∫ ξ in Ioi (0:ℝ), B*Complex.exp (-ΦLimit (-(B*(ξ:ℂ))))/(W+B*(ξ:ℂ)))) := by
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let f (n : ℕ) (ξ : ℝ) := B*Complex.exp (-Φ n (-(B*(ξ:ℂ))))/(W+B*(ξ:ℂ))
  let F (n : ℕ) := (Iic (r/h n)).indicator (f n)
  let G (ξ : ℝ) := (‖B‖/W.re)*Real.exp (-c*ξ^3+|u| * ξ)
  have hGI : Integrable G μ := (integrableOn_exp_neg_cubic_add_linear hc u).const_mul _
  have hFM (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ measurableSet_Iic
    have hΦ : Measurable (fun ξ : ℝ => Φ n (-(B*(ξ:ℂ)))) :=
      (hMeas n).comp (by fun_prop)
    unfold f
    fun_prop
  have hBound : ∀ᶠ n in atTop, ∀ᵐ ξ ∂μ, ‖F n ξ‖ ≤ G ξ := by
    filter_upwards [hPhase] with n hn
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with ξ hξ
    by_cases hξn : ξ ∈ Iic (r/h n)
    · dsimp only [F]
      rw [indicator_of_mem hξn]
      exact norm_dysonRayIntegrand_le (Φ n) hB hW (show 0 < ξ from hξ).le (hn ξ ⟨hξ,hξn⟩)
    · dsimp only [F]
      rw [indicator_of_notMem hξn,norm_zero]
      exact mul_nonneg (div_nonneg (norm_nonneg _) hW.le) (Real.exp_nonneg _)
  have hConv : ∀ᵐ ξ ∂μ, Tendsto (fun n => F n ξ) atTop
      (𝓝 (B*Complex.exp (-ΦLimit (-(B*(ξ:ℂ))))/(W+B*(ξ:ℂ)))) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with ξ hξ
    have hP : 0 < ξ+1 := by linarith [show 0 < ξ from hξ]
    have hSmall := hLim.eventually_lt_const (div_pos hr hP)
    have hVal := ((Complex.continuous_exp.continuousAt.tendsto.comp
      (hPoint (-(B*(ξ:ℂ)))).neg).const_mul B).div_const (W+B*(ξ:ℂ))
    apply hVal.congr'
    filter_upwards [hSmall] with n hn
    have hξn : ξ ∈ Iic (r/h n) := by
      apply (le_div_iff₀ (h₀ n)).mpr
      have h := (lt_div_iff₀ hP).mp hn
      linarith [h₀ n]
    dsimp only [F]
    rw [indicator_of_mem hξn]
    rfl
  have h := tendsto_integral_filter_of_dominated_convergence G (Eventually.of_forall hFM)
    hBound hGI hConv
  apply h.congr
  intro n
  dsimp only [F,μ]
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  rw [inter_comm]
  rfl

end

end AggarwalHuang
