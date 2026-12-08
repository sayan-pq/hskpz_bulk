import AggarwalHuang.PuncturedUpperHalfPlaneDerivativeLogarithm
import AggarwalHuang.PuncturedUpperHalfPlaneDerivativeSchwarz

/-!
# The punctured upper-half-plane derivative estimate

A genuine holomorphic logarithm of the punctured-disk Möbius transform
and Schwarz's lemma give the explicit logarithmic derivative bound.
-/
namespace AggarwalHuang
open Set Metric Complex
open scoped ComplexConjugate
noncomputable section

theorem puncturedDisk_logarithmic_derivative_bound {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball c R))
    (hNonzero : ∀ w ∈ ball c R,g w ≠ 0)
    (hUnit : ∀ w ∈ ball c R,‖g w‖ < 1) :
    R*‖deriv g c/g c‖ ≤ -2*Real.log ‖g c‖ := by
  obtain ⟨L,hL⟩ := exists_holomorphic_log_on_ball hR hg hNonzero
  have hDiff : DifferentiableOn ℂ L (ball c R) :=
    fun w hw => (hL w hw).1.differentiableAt.differentiableWithinAt
  have hNorm (w : ℂ) (hw : w ∈ ball c R) : Real.exp (L w).re=‖g w‖ := by
    simpa only [Complex.norm_exp] using congrArg norm (hL w hw).2
  have hLeft (w : ℂ) (hw : w ∈ ball c R) : (L w).re < 0 :=
    Real.exp_lt_one_iff.mp ((hNorm w hw).trans_lt (hUnit w hw))
  have hRe : (L c).re=Real.log ‖g c‖ := by
    rw [←hNorm c (mem_ball_self hR),Real.log_exp]
  have hBound := leftHalfPlane_derivative_bound_on_ball hR hDiff hLeft
  rw [(hL c (mem_ball_self hR)).1.deriv,hRe] at hBound
  exact hBound

lemma norm_sub_lt_norm_sub_conj_of_im_pos {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    ‖a-b‖ < ‖a-conj b‖ := by
  have hSq : ‖a-conj b‖^2-‖a-b‖^2=4*a.im*b.im := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.conj_re,Complex.conj_im,
      Complex.sub_re,Complex.sub_im]
    ring
  nlinarith [norm_nonneg (a-b),norm_nonneg (a-conj b),mul_pos ha hb]

/-- The exact disk-center estimate for a holomorphic map into the upper
half-plane omitting the fixed upper point z. -/
theorem puncturedUpperHalfPlane_derivative_bound {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R)) (hz : 0 < z.im)
    (hUpper : ∀ w ∈ ball c R,0 < (f w).im)
    (hOmit : ∀ w ∈ ball c R,f w ≠ z) :
    R*‖deriv f c‖*(2*z.im)/(‖f c-z‖*‖f c-conj z‖) ≤
      2*Real.log (‖f c-conj z‖/‖f c-z‖) := by
  let g (w : ℂ) := (f w-z)/(f w-conj z)
  have hDen (w : ℂ) (hw : w ∈ ball c R) : f w-conj z ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.conj_im,Complex.zero_im] at hIm
    linarith [hUpper w hw]
  have hg : DifferentiableOn ℂ g (ball c R) :=
    (hf.sub_const z).div (hf.sub_const (conj z)) hDen
  have hgNonzero (w : ℂ) (hw : w ∈ ball c R) : g w ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (hOmit w hw)) (hDen w hw)
  have hgUnit (w : ℂ) (hw : w ∈ ball c R) : ‖g w‖ < 1 := by
    rw [show g w=(f w-z)/(f w-conj z) from rfl,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (hDen w hw))).mpr
      (norm_sub_lt_norm_sub_conj_of_im_pos (hUpper w hw) hz)
  have hBound := puncturedDisk_logarithmic_derivative_bound hR hg hgNonzero hgUnit
  have hc : c ∈ ball c R := mem_ball_self hR
  have hD := (hf.differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt
  have hDg := (hD.sub_const z).div (hD.sub_const (conj z)) (hDen c hc)
  have hDerivG : deriv g c=(deriv f c*(f c-conj z)-(f c-z)*deriv f c)/(f c-conj z)^2 := hDg.deriv
  have hRatio : deriv g c/g c=
      deriv f c*(z-conj z)/((f c-z)*(f c-conj z)) := by
    rw [hDerivG]
    dsimp only [g]
    field_simp [hDen c hc,sub_ne_zero.mpr (hOmit c hc)]
    ring
  have hNNum : ‖f c-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hOmit c hc))
  have hNDen : ‖f c-conj z‖ ≠ 0 := norm_ne_zero_iff.mpr (hDen c hc)
  calc
    R*‖deriv f c‖*(2*z.im)/(‖f c-z‖*‖f c-conj z‖)=R*‖deriv g c/g c‖ := by
      rw [hRatio]
      simp only [norm_div,norm_mul,Complex.sub_conj,Complex.norm_I,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hz,mul_one]
      ring
    _ ≤ -2*Real.log ‖g c‖ := hBound
    _ = 2*Real.log (‖f c-conj z‖/‖f c-z‖) := by
      dsimp only [g]
      rw [norm_div,Real.log_div hNNum hNDen,Real.log_div hNDen hNNum]
      ring

end
end AggarwalHuang
