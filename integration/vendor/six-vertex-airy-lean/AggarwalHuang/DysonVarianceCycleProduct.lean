import AggarwalHuang.DysonSeparatedKernelIntegrability
import AggarwalHuang.DysonVarianceCycleIntegrability

/-!
# The reversed kernel product as one genuine four-contour integral

The double-integral kernels use opposite exterior lines. Their finite
product integral is exactly the interleaved contour factor of the
absolutely integrable physical variance cycle.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1200000 in
theorem dysonDeformedKernel_reverseProduct_eq_cycle_productIntegral {n : ℕ} [Nonempty (Fin n)]
    {t r cR cL : ℝ} (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (s y z : ℝ) :
    ((dysonDeformedKernel t x y z*dysonDeformedKernel t x z y:ℝ):ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
      ∫ q : (ℝ × ℝ) × (ℝ × ℝ),dysonVarianceCycleSeparatedIntegrand x t s cR cL r ((y,z),q)
        ∂(volume.prod (volume.restrict (Ioc 0 (2*Real.pi)))).prod
          (volume.prod (volume.restrict (Ioc 0 (2*Real.pi)))) := by
  let P := (((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)
  let F := dysonSeparatedKernelDoubleIntegrand x t y z cR r
  let G := dysonSeparatedKernelDoubleIntegrand x t z y cL r
  let ν := (volume : Measure ℝ).prod (volume.restrict (Ioc 0 (2*Real.pi)))
  have hAbsR : r < |cR| := by rw [abs_of_pos (hr.trans hcR)];exact hcR
  have hAbsL : r < |cL| := by rw [abs_of_neg (hcL.trans (neg_neg_of_pos hr))];linarith only [hcL]
  have hNodeW (c : ℝ) (hc : r < |c|) (a : ℝ) (i : Fin n) :
      (c:ℂ)+(a:ℂ)*I ≠ (x i:ℂ) := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] at h
    rw [h] at hc
    exact (not_lt_of_ge hc.le) (hInside i)
  have hNodeZ (θ : ℝ) (i : Fin n) : circleMap (0:ℂ) r θ ≠ (x i:ℂ) := by
    intro he
    have hN : ‖circleMap (0:ℂ) r θ‖=r := by simp [abs_of_pos hr]
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hN
    exact (hInside i).ne hN
  have hK₁ : (dysonDeformedKernel t x y z:ℂ)=P*(∫ p,F p ∂ν) :=
    dysonDeformedKernel_eq_separated_doubleIntegral ht hr hAbsR hx hInside y z
  have hK₂ : (dysonDeformedKernel t x z y:ℂ)=P*(∫ p,G p ∂ν) :=
    dysonDeformedKernel_eq_separated_doubleIntegral ht hr hAbsL hx hInside z y
  rw [Complex.ofReal_mul,hK₁,hK₂]
  change (P*_)*(P*_)=P^2*_
  calc
    _ = P^2*((∫ p,F p ∂ν)*(∫ p,G p ∂ν)) := by ring
    _ = P^2*(∫ q : (ℝ × ℝ) × (ℝ × ℝ),F q.1*G q.2 ∂ν.prod ν) := by rw [integral_prod_mul]
    _ = _ := by
      apply congrArg (fun z : ℂ => P^2*z)
      apply integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only [F,G,dysonSeparatedKernelDoubleIntegrand,dysonVarianceCycleSeparatedIntegrand,
        dysonVarianceCyclePhysicalIntegrand]
      rw [exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t y z
        (hNodeW cR hAbsR q.1.1) (hNodeZ q.1.2),
        exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t z y
          (hNodeW cL hAbsL q.2.1) (hNodeZ q.2.2)]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

end
end AggarwalHuang
