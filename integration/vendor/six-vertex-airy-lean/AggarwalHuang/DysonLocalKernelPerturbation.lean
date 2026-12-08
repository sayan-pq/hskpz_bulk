import AggarwalHuang.SmallSupportDysonLocalKernel
import AggarwalHuang.DysonKernelResidueRatio

/-!
# Microscopic changes of the two observations in a saddle kernel
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def dysonLocalKernelPerturbationFactor (t u δy δz : ℝ) (w z : ℂ) : ℂ :=
  Complex.exp (-((δy/t:ℝ):ℂ)*(w-(u:ℂ))+((δz/t:ℝ):ℂ)*(z-(u:ℂ)))

/-- Changing the two observations produces a linear perturbation of the
phase after removing the real Gaussian gauge. -/
theorem finiteDysonPhase_offDiagonal_perturbation_gauge {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : t≠0) (u y δy δz : ℝ) (w z : ℂ) :
    Complex.exp (-((((y+δz-(y+δy))/t:ℝ):ℂ)*(u:ℂ))-
        ((((y+δy)^2-(y+δz)^2)/(2*t):ℝ):ℂ))*
      Complex.exp (finiteDysonPhase t (y+δy) x w-finiteDysonPhase t (y+δz) x z) =
      dysonLocalKernelPerturbationFactor t u δy δz w z*
        Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z) := by
  unfold dysonLocalKernelPerturbationFactor
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold finiteDysonPhase
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht]
  ring

theorem saddle_linear_observation_perturbation_le {N v : ℝ}
    (hN : 0<N) (hv : 0<v) (hNv : 1≤N*v^3) (q : ℝ) :
    |q|/(2*v)≤(N*v/80)*q^2+5 := by
  have hQ : q^2≤N*v^3*q^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hNv (sq_nonneg q)
  have h0 : 40*v*|q|≤N*v^3*q^2+400*v^2 := by
    nlinarith only [sq_nonneg (|q|-20*v),sq_abs q,hQ]
  apply (div_le_iff₀ (show 0<2*v by positivity)).mpr
  apply (mul_le_mul_iff_right₀ (show 0<40*v by positivity)).mp
  nlinarith only [h0]

/-- Perturbations on the local spacing scale use at most half of the
Gaussian decay along the two transverse rays. -/
theorem norm_dysonLocalKernelPerturbationFactor_le {N v : ℝ}
    (hN : 0<N) (hv : 0<v) (hNv : 1≤N*v^3) {u δy δz q r : ℝ}
    (hδy : N*|δy|≤v⁻¹) (hδz : N*|δz|≤v⁻¹) {w z : ℂ}
    (hw : (w-(u:ℂ)).re=q/2) (hz : (z-(u:ℂ)).re= -r/2) :
    ‖dysonLocalKernelPerturbationFactor N⁻¹ u δy δz w z‖≤
      Real.exp 10*Real.exp ((N*v/80)*(q^2+r^2)) := by
  have hParam {δ q : ℝ} (hδ : N*|δ|≤v⁻¹) : |N*δ*q/2|≤|q|/(2*v) := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos hN,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      N*|δ| * |q|/2≤(v⁻¹*|q|)/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hδ (abs_nonneg _)) (by norm_num)
      _ = _ := by field_simp [hv.ne']
  have hY := (le_abs_self (N*δy*q/2)).trans (hParam hδy)
  have hY' := (neg_le_abs (N*δy*q/2)).trans (hParam hδy)
  have hZ := (neg_le_abs (N*δz*r/2)).trans (hParam hδz)
  have hQ := saddle_linear_observation_perturbation_le hN hv hNv q
  have hR := saddle_linear_observation_perturbation_le hN hv hNv r
  have hRe : (-((δy/N⁻¹:ℝ):ℂ)*(w-(u:ℂ))+((δz/N⁻¹:ℝ):ℂ)*(z-(u:ℂ))).re =
      -(N*δy*q/2)-(N*δz*r/2) := by
    simp only [Complex.add_re,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,hw,hz,div_eq_mul_inv,inv_inv]
    ring
  unfold dysonLocalKernelPerturbationFactor
  rw [Complex.norm_exp,hRe,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hY',hZ,hQ,hR]

end
end AggarwalHuang
