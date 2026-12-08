import AggarwalHuang.DysonTwoSidedSeparatedKernel
import AggarwalHuang.DysonCircularPhaseResidue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute two-dimensional integrability on either exterior vertical line
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory Metric
open scoped Topology

noncomputable section

theorem exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio {n : ℕ}
    (x : Fin n → ℝ) (t y z : ℝ) {w v : ℂ}
    (hw : ∀ i,w ≠ (x i:ℂ)) (hv : ∀ i,v ≠ (x i:ℂ)) :
    Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t z x v)=
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y w*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t z v)⁻¹ := by
  rw [Complex.exp_sub,exp_finiteDysonPhase_eq x t y w hw,exp_finiteDysonPhase_eq x t z v hv]
  unfold gaussianInverseHeatIntegrand
  rw [div_eq_mul_inv]
  ring

theorem exists_bound_inv_gaussianInverseHeat_source_circle {n : ℕ}
    (x : Fin n → ℝ) (t s : ℝ) {r : ℝ} (hx : ∀ i,|x i| < r) :
    ∃ B : ℝ,0 ≤ B ∧ ∀ z ∈ sphere (0:ℂ) r,
      ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t s z)⁻¹‖ ≤ B := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t s
  have hCont : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hNZ (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : F z ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    have hN : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hN
    exact (hx i).ne hN
  obtain ⟨b,hb⟩ := (isCompact_sphere (0:ℂ) r).bddAbove_image
    ((hCont.continuousOn.inv₀ hNZ).norm)
  exact ⟨max b 0,le_max_right _ _,fun z hz => (hb ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩

def dysonSeparatedKernelDoubleIntegrand {n : ℕ} (x : Fin n → ℝ)
    (t y z c r : ℝ) (p : ℝ × ℝ) : ℂ :=
  let w := (c:ℂ)+(p.1:ℂ)*I
  let v := circleMap (0:ℂ) r p.2
  (v*I)*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y w*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t z v)⁻¹/(w-v))

theorem integrable_dysonSeparatedKernelDoubleIntegrand {n : ℕ}
    (x : Fin n → ℝ) {t r c : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hc : r < |c|) (hx : ∀ i,|x i| < r) (y z : ℝ) :
    Integrable (dysonSeparatedKernelDoubleIntegrand x t y z c r)
      (volume.prod (volume.restrict (Ioc 0 (2*Real.pi)))) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let W := fun a : ℝ => (c:ℂ)+(a:ℂ)*I
  let Z := fun θ : ℝ => circleMap (0:ℂ) r θ
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
  obtain ⟨B,hBNonneg,hB⟩ := exists_bound_inv_gaussianInverseHeat_source_circle x t z hx
  have hZ (θ : ℝ) : ‖Z θ‖=r := by simp [Z,abs_of_pos hr]
  have hZS (θ : ℝ) : Z θ ∈ sphere (0:ℂ) r := by simpa only [mem_sphere,dist_zero_right] using hZ θ
  have hSep (a θ : ℝ) : |c|-r ≤ ‖W a-Z θ‖ := by
    have hW : |c| ≤ ‖W a‖ := by
      simpa only [W,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] using Complex.abs_re_le_norm (W a)
    have h := norm_sub_norm_le (W a) (Z θ)
    rw [hZ] at h
    linarith only [hW,h]
  letI : IsFiniteMeasure ν := ⟨by simp only [ν,Measure.restrict_apply_univ,Real.volume_Ioc];finiteness⟩
  let K := r*B/(|c|-r)
  have hFW : Integrable (fun a : ℝ => ‖F (W a)‖) :=
    (integrable_gaussianInverseHeatIntegrand_vertical (dysonStartingPolynomial x) ht y c).norm
  have hDom : Integrable (fun p : ℝ × ℝ => K*‖F (W p.1)‖*(1:ℝ)) (volume.prod ν) :=
    (hFW.const_mul K).mul_prod (integrable_const _)
  have hMeas : Measurable (dysonSeparatedKernelDoubleIntegrand x t y z c r) := by
    unfold dysonSeparatedKernelDoubleIntegrand gaussianInverseHeatIntegrand
    fun_prop
  apply hDom.mono' hMeas.aestronglyMeasurable
  exact ae_of_all _ fun p => by
    change ‖(Z p.2*I)*(F (W p.1)*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t z (Z p.2))⁻¹/(W p.1-Z p.2))‖ ≤ _
    simp only [norm_mul,norm_I,mul_one,norm_div]
    rw [hZ]
    have hNum := mul_le_mul_of_nonneg_left (hB _ (hZS p.2)) (norm_nonneg (F (W p.1)))
    have hQuot := (div_le_div_of_nonneg_right hNum (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hBNonneg) (sub_pos.mpr hc) (hSep p.1 p.2))
    exact (mul_le_mul_of_nonneg_left hQuot hr.le).trans_eq (by dsimp only [K];ring)

theorem dysonDeformedKernel_eq_separated_doubleIntegral {n : ℕ} [Nonempty (Fin n)]
    {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < |c|)
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (y z : ℝ) :
    (dysonDeformedKernel t x y z:ℂ)=
      (((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)*
        ∫ p : ℝ × ℝ,dysonSeparatedKernelDoubleIntegrand x t y z c r p
          ∂volume.prod (volume.restrict (Ioc 0 (2*Real.pi))) := by
  let W := fun a : ℝ => (c:ℂ)+(a:ℂ)*I
  let Z := fun θ : ℝ => circleMap (0:ℂ) r θ
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  have hNodeW (a : ℝ) (i : Fin n) : W a ≠ (x i:ℂ) := by
    intro he
    have hRe : (W a).re=c := by simp only [W,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
    rw [he,Complex.ofReal_re] at hRe
    exact (not_lt_of_ge hc.le) (hRe.symm ▸ hInside i)
  have hNormZ (θ : ℝ) : ‖Z θ‖=r := by simp [Z,abs_of_pos hr]
  have hNodeZ (θ : ℝ) (i : Fin n) : Z θ ≠ (x i:ℂ) := by
    intro he
    have h := hNormZ θ
    rw [he,Complex.norm_real,Real.norm_eq_abs] at h
    exact (hInside i).ne h
  have hExp (a θ : ℝ) : Complex.exp (finiteDysonPhase t y x (W a)-finiteDysonPhase t z x (Z θ))=
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y (W a)*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t z (Z θ))⁻¹ := by
    rw [Complex.exp_sub,exp_finiteDysonPhase_eq x t y (W a) (hNodeW a),
      exp_finiteDysonPhase_eq x t z (Z θ) (hNodeZ θ)]
    unfold gaussianInverseHeatIntegrand
    rw [div_eq_mul_inv]
    ring
  have hCircle (a : ℝ) :
      (∮ v in C((0:ℂ),r),Complex.exp (finiteDysonPhase t y x (W a)-finiteDysonPhase t z x v)/(W a-v))=
        ∫ θ,dysonSeparatedKernelDoubleIntegrand x t y z c r (a,θ) ∂ν := by
    unfold circleIntegral
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    apply integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [deriv_circleMap,smul_eq_mul]
    change (Z θ*I)*(Complex.exp (finiteDysonPhase t y x (W a)-finiteDysonPhase t z x (Z θ))/(W a-Z θ))=_
    rw [hExp]
    rfl
  have hK := dysonDeformedKernel_eq_separatedPhase_of_real_separation ht hr hc hx hInside y z
  change (dysonDeformedKernel t x y z:ℂ)=((2*Real.pi*t:ℝ):ℂ)⁻¹*
    ((2*Real.pi*I:ℂ)⁻¹*∫ a,∮ v in C((0:ℂ),r),
      Complex.exp (finiteDysonPhase t y x (W a)-finiteDysonPhase t z x v)/(W a-v)) at hK
  simp_rw [hCircle] at hK
  rw [←integral_prod _ (integrable_dysonSeparatedKernelDoubleIntegrand x ht hr hc hInside y z)] at hK
  simpa only [mul_assoc] using hK

end
end AggarwalHuang
