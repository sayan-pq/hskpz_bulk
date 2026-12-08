import AggarwalHuang.AiryDifferential
import AggarwalHuang.AiryCounting
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quadratic vanishing of the equal-time Airy two-point density

The Airy kernel is a Gram kernel. Its (2\times2) determinant is
bounded by the norm of one Airy translate times the squared distance
between the two translates.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory SixVertexJams.Airy
open scoped Topology

noncomputable section

private theorem airy_translate_sq_integral_le {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (h : ∀ u > 0, |f u| ≤ C*Real.exp (-u)) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    Integrable (fun u => f u^2) μ ∧
    (∫ u, f u^2 ∂μ) ≤ C^2*(∫ u, Real.exp (-2*u) ∂μ) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hI : Integrable (fun u => Real.exp (-2*u)) μ :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0
  have hB : ∀ᵐ u ∂μ, ‖f u^2‖ ≤ C^2*Real.exp (-2*u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_pow,Real.norm_eq_abs]
    calc
      _ ≤ (C*Real.exp (-u))^2 :=
        pow_le_pow_left₀ (abs_nonneg _) (h u hu) _
      _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; push_cast; ring_nf
  have hF := (hI.const_mul (C^2)).mono' (hf.pow 2).aestronglyMeasurable hB
  refine ⟨hF,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hF (hI.const_mul _) (hB.mono fun u hu =>
    (show f u^2 ≤ ‖f u^2‖ from by rw [Real.norm_eq_abs]; exact le_abs_self _).trans hu)

set_option maxHeartbeats 600000 in
/-- The equal-time pair density is bounded by a constant times the square of the separation. -/
theorem exists_airyTwoPointDensity_quadratic_bound (a : ℝ) :
    ∃ C ≥ 0, ∀ x ≥ a, ∀ y ≥ a,
      airyKernel x x*airyKernel y y - (airyKernel x y)^2 ≤ C*(y-x)^2 := by
  obtain ⟨K,hK,hAi⟩ := exists_ai_exp_bound (show (1:ℝ) > 0 by norm_num)
  obtain ⟨K',hK',hD⟩ := exists_aiPrime_exp_bound
  let M := K*Real.exp (-a)
  let N := K'*Real.exp (-a)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let V := ∫ u, Real.exp (-2*u) ∂μ
  have hV : 0 ≤ V := integral_nonneg fun _ => Real.exp_nonneg _
  refine ⟨(M^2*V)*(N^2*V),mul_nonneg (mul_nonneg (sq_nonneg _) hV)
    (mul_nonneg (sq_nonneg _) hV),?_⟩
  intro x hx y hy
  let f (u : ℝ) := ai (x+u)
  let g (u : ℝ) := ai (y+u)
  have hai : Continuous ai :=
    (show Differentiable ℝ ai from fun x => (hasDerivAt_ai x).differentiableAt).continuous
  have hf : Continuous f := hai.comp (continuous_const.add continuous_id)
  have hg : Continuous g := hai.comp (continuous_const.add continuous_id)
  have hValue (z : ℝ) (hz : a ≤ z) (u : ℝ) : |ai (z+u)| ≤ M*Real.exp (-u) := by
    calc
      _ ≤ K*Real.exp (-1*(z+u)) := hAi _
      _ ≤ K*Real.exp (-a + -u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK
      _ = _ := by rw [Real.exp_add,mul_assoc]
  have hSqF := airy_translate_sq_integral_le hf (fun u _ => hValue x hx u)
  have hSqG := airy_translate_sq_integral_le hg (fun u _ => hValue y hy u)
  have hFG : Integrable (fun u => f u*g u) μ := by
    have hLf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hSqF.1
    have hLg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hSqG.1
    exact hLf.integrable_mul hLg
  have hDiff (u : ℝ) : |g u-f u| ≤ (N*|y-x|)*Real.exp (-u) := by
    have hLip := (convex_Ici (a+u)).norm_image_sub_le_of_norm_deriv_le
      (f := ai) (C := N*Real.exp (-u)) (fun z _ => (hasDerivAt_ai z).differentiableAt)
      (fun z hz => by
        rw [(hasDerivAt_ai z).deriv,Real.norm_eq_abs]
        refine (hD z).trans ?_
        have hz' : -z ≤ -a + -u := by linarith only [(show a+u ≤ z from hz)]
        calc
          _ ≤ K'*Real.exp (-a + -u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz') hK'
          _ = _ := by rw [Real.exp_add,mul_assoc])
      (show x+u ∈ Ici (a+u) from add_le_add_left hx _)
      (show y+u ∈ Ici (a+u) from add_le_add_left hy _)
    simpa only [f,g,Real.norm_eq_abs,add_sub_add_right_eq_sub,mul_right_comm] using hLip
  have hSqDiff := airy_translate_sq_integral_le (hg.sub hf) (fun u _ => hDiff u)
  have hExp : (∫ u, (g u-f u)^2 ∂μ) =
      (∫ u, g u^2 ∂μ)-2*(∫ u, f u*g u ∂μ)+(∫ u, f u^2 ∂μ) := by
    simp_rw [show ∀ u, (g u-f u)^2 = g u^2 - 2*(f u*g u) + f u^2 from fun u => by ring]
    have hFI : Integrable (fun u => f u^2) μ := hSqF.1
    have hGI : Integrable (fun u => g u^2) μ := hSqG.1
    have hFGI := hFG.const_mul (2:ℝ)
    have hAdd := integral_add (hGI.sub hFGI) hFI
    have hSub := integral_sub hGI hFGI
    simp only [Pi.sub_apply] at hAdd hSub
    rw [hAdd,hSub,integral_const_mul]
  simp only [airyKernel,← pow_two]
  change (∫ u, f u^2 ∂μ)*(∫ u, g u^2 ∂μ)-(∫ u, f u*g u ∂μ)^2 ≤ _
  calc
    _ ≤ (∫ u, f u^2 ∂μ)*(∫ u, (g u-f u)^2 ∂μ) := by
      rw [hExp]
      nlinarith only [sq_nonneg ((∫ u, f u*g u ∂μ)-(∫ u, f u^2 ∂μ))]
    _ ≤ (M^2*V)*((N*|y-x|)^2*V) :=
      mul_le_mul hSqF.2 hSqDiff.2 (integral_nonneg fun _ => sq_nonneg _)
        (mul_nonneg (sq_nonneg _) hV)
    _ = _ := by rw [mul_pow N |y-x| 2,sq_abs]; ring

end

end AggarwalHuang
