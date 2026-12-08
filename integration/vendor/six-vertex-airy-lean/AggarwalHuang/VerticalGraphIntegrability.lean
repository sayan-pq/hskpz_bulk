import AggarwalHuang.VerticalGraphCrossing
import AggarwalHuang.DysonCircularPhaseResidue

/-!
# Gaussian pole integrability along bounded vertical graphs
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

theorem VerticalGraph.exists_inverse_norm_bound (γ : VerticalGraph) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℝ, ‖(γ.path a-z)⁻¹‖ ≤ K := by
  have hC : Continuous (fun a : ℝ => ‖(γ.path a-z)⁻¹‖) :=
    ((γ.continuous_path.sub continuous_const).inv₀
      (fun a => sub_ne_zero.mpr (γ.path_ne hz a))).norm
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := z.im-1) (b := z.im+1)).bddAbove_image hC.continuousOn
  refine ⟨max K 1,le_max_right _ _,fun a => ?_⟩
  by_cases ha : a ∈ Icc (z.im-1) (z.im+1)
  · exact (hK (mem_image_of_mem _ ha)).trans (le_max_left _ _)
  · have hIm : 1 ≤ |a-z.im| := by
      by_cases hLo : z.im-1 ≤ a
      · have hHi : z.im+1 < a := lt_of_not_ge (fun hHi => ha ⟨hLo,hHi⟩)
        rw [abs_of_pos (by linarith)]
        linarith
      · have hLo' : a < z.im-1 := lt_of_not_ge hLo
        rw [abs_of_neg (by linarith)]
        linarith
    have hNorm : 1 ≤ ‖γ.path a-z‖ := hIm.trans (by
      simpa only [Complex.sub_im,γ.im_path] using Complex.abs_im_le_norm (γ.path a-z))
    rw [norm_inv]
    exact (inv_le_one_of_one_le₀ hNorm).trans (le_max_right _ _)

theorem VerticalGraph.integrable_gaussian_div_pole (γ : VerticalGraph)
    {B M : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B)
    (hVel : AEStronglyMeasurable γ.velocity volume)
    (hM : ∀ a : ℝ, ‖γ.velocity a‖ ≤ M)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (y : ℝ) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) (k : ℕ) :
    Integrable (fun a : ℝ => γ.velocity a*
      (gaussianInverseHeatIntegrand p t y (γ.path a)/(γ.path a-z)^k)) := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨K,hK,hInv⟩ := γ.exists_inverse_norm_bound z hz
  have hK₀ : 0 ≤ K := le_trans zero_le_one hK
  obtain ⟨g,hgi,_,_,hg⟩ := exists_gaussianInverseHeatIntegrand_strip_bound p ht y (-B) B
  have hFC : Continuous (gaussianInverseHeatIntegrand p t y) :=
    (differentiable_gaussianInverseHeatIntegrand p t y).continuous
  have hMeas : AEStronglyMeasurable (fun a : ℝ => γ.velocity a*
      (gaussianInverseHeatIntegrand p t y (γ.path a)/(γ.path a-z)^k)) volume :=
    hVel.mul (((hFC.comp γ.continuous_path).div
      ((γ.continuous_path.sub continuous_const).pow k)
      (fun a => pow_ne_zero k (sub_ne_zero.mpr (γ.path_ne hz a)))).aestronglyMeasurable)
  apply (hgi.const_mul (M*K^k)).mono' hMeas
  apply ae_of_all
  intro a
  have ha : (γ.path a).re ∈ [[-B,B]] := by
    rw [uIcc_of_le (by linarith : -B ≤ B)]
    exact abs_le.mp (hB a)
  have hF : ‖gaussianInverseHeatIntegrand p t y (γ.path a)‖ ≤ g a := by
    have hPath : γ.path a = verticalLinePoint (γ.path a).re a := γ.path_eq_linePoint a
    rw [hPath]
    exact hg (γ.path a).re ha a
  have hg₀ : 0 ≤ g a := (norm_nonneg _).trans hF
  rw [div_eq_mul_inv,norm_mul,norm_mul,← inv_pow,norm_pow]
  have hPow := pow_le_pow_left₀ (norm_nonneg (γ.path a-z)⁻¹) (hInv a) k
  calc
    ‖γ.velocity a‖*(‖gaussianInverseHeatIntegrand p t y (γ.path a)‖*‖(γ.path a-z)⁻¹‖^k)
        ≤ M*(g a*K^k) := mul_le_mul (hM a)
          (mul_le_mul hF hPow (by positivity) hg₀) (by positivity) hM₀
    _ = M*K^k*g a := by ring

end

end AggarwalHuang
