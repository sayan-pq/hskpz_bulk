import AggarwalHuang.DysonPhaseAscentHeight
import AggarwalHuang.DysonPhaseLocalInverse

/-!
# Genuine high points on every fixed imaginary phase level

At each positive height, the imaginary phase crosses every real value
as the real coordinate varies. For large heights the crossing real
coordinates stay close to the observation point, while the real phase
tends below any prescribed level. These points seed the upper descent.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_real_fixed_height_phase_im {n : ℕ} (x : Fin n → ℝ)
    {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (E θ : ℝ) :
    ∃ u : ℝ,u ∈ Icc (E+t*(θ-(n:ℝ)*Real.pi-1)/v) (E+t*(θ+1)/v) ∧
      (finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im=θ := by
  let L := E+t*(θ-(n:ℝ)*Real.pi-1)/v
  let R := E+t*(θ+1)/v
  let f := fun u : ℝ => (finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im
  have hPath : Continuous (fun u : ℝ => stieltjesSpectralPoint u v) := by
    unfold stieltjesSpectralPoint
    fun_prop
  have hCont : Continuous f := Complex.continuous_im.comp
    ((differentiableOn_finiteDysonPhase_upper x ht E).continuousOn.comp_continuous hPath
      (fun u => by change 0 < (stieltjesSpectralPoint u v).im; simpa only [stieltjesSpectralPoint_im] using hv))
  have hLR : L ≤ R := by
    have hN : 0 ≤ (n:ℝ)*Real.pi := mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le
    dsimp only [L,R]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hN] : θ-(n:ℝ)*Real.pi-1 ≤ θ+1) ht.le) hv.le) E
  have hLinearL : (L-E)*v/t=θ-(n:ℝ)*Real.pi-1 := by
    dsimp only [L]
    field_simp [ht.ne',hv.ne']
    ring
  have hLinearR : (R-E)*v/t=θ+1 := by
    dsimp only [R]
    field_simp [ht.ne',hv.ne']
    ring
  have hLeft : f L ≤ θ-1 := by
    have hArgs : (∑ i,Complex.arg (stieltjesSpectralPoint L v-(x i:ℂ))) ≤ (n:ℝ)*Real.pi := by
      calc
        _ ≤ ∑ _i : Fin n,Real.pi := Finset.sum_le_sum fun i _ => Complex.arg_le_pi _
        _ = _ := by simp [nsmul_eq_mul]
    have h := im_finiteDysonPhase_eq_linear_height_add_args x t E (stieltjesSpectralPoint L v)
    simp only [stieltjesSpectralPoint_re,stieltjesSpectralPoint_im,hLinearL] at h
    change f L=_ at h
    linarith only [h,hArgs]
  have hRight : θ+1 ≤ f R := by
    have hArgs : 0 ≤ ∑ i,Complex.arg (stieltjesSpectralPoint R v-(x i:ℂ)) := by
      apply Finset.sum_nonneg
      intro i _
      apply Complex.arg_nonneg_iff.mpr
      simpa only [Complex.sub_im,Complex.ofReal_im,stieltjesSpectralPoint_im,sub_zero] using hv.le
    have h := im_finiteDysonPhase_eq_linear_height_add_args x t E (stieltjesSpectralPoint R v)
    simp only [stieltjesSpectralPoint_re,stieltjesSpectralPoint_im,hLinearR] at h
    change f R=_ at h
    linarith only [h,hArgs]
  exact intermediate_value_Icc hLR hCont.continuousOn (show θ ∈ Icc (f L) (f R) from
    ⟨by linarith only [hLeft],by linarith only [hRight]⟩)

theorem exists_high_upper_point_fixed_phase_below_real_level {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E θ a H : ℝ) :
    ∃ w : ℂ,H < w.im ∧ 0 < w.im ∧ (finiteDysonPhase t E x w).im=θ ∧
      (finiteDysonPhase t E x w).re < a := by
  let B := |E|+1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨R,hR⟩ := (isBounded_upper_finiteDysonPhase_superlevel_vertical_strip x ht E a B hB).exists_norm_le
  have hEConst : Tendsto (fun _ : ℝ => E) atTop (𝓝 E) := tendsto_const_nhds
  have hLeftLimit : Tendsto (fun v : ℝ => E+t*(θ-(n:ℝ)*Real.pi-1)/v) atTop (𝓝 E) := by
    have h := hEConst.add (tendsto_inv_atTop_zero.const_mul (t*(θ-(n:ℝ)*Real.pi-1)))
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using h
  have hRightLimit : Tendsto (fun v : ℝ => E+t*(θ+1)/v) atTop (𝓝 E) := by
    have h := hEConst.add (tendsto_inv_atTop_zero.const_mul (t*(θ+1)))
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using h
  have hL : ∀ᶠ v : ℝ in atTop,E-1 < E+t*(θ-(n:ℝ)*Real.pi-1)/v :=
    hLeftLimit.eventually (Ioi_mem_nhds (by linarith : E-1 < E))
  have hU : ∀ᶠ v : ℝ in atTop,E+t*(θ+1)/v < E+1 :=
    hRightLimit.eventually (Iio_mem_nhds (by linarith : E < E+1))
  obtain ⟨v,hvL,hvU,hvLarge⟩ := (hL.and (hU.and (eventually_ge_atTop (max 0 (max H R)+1)))).exists
  have hv : 0 < v := by have h := le_max_left (0:ℝ) (max H R); linarith only [h,hvLarge]
  have hvH : H < v := by have h := (le_max_left H R).trans (le_max_right (0:ℝ) (max H R)); linarith only [h,hvLarge]
  have hvR : R < v := by have h := (le_max_right H R).trans (le_max_right (0:ℝ) (max H R)); linarith only [h,hvLarge]
  obtain ⟨u,hu,hPhase⟩ := exists_real_fixed_height_phase_im x ht hv E θ
  have hReal : |u| ≤ B := by
    rw [abs_le]
    dsimp only [B]
    constructor <;> linarith only [hu.1,hu.2,hvL,hvU,neg_abs_le E,le_abs_self E]
  refine ⟨stieltjesSpectralPoint u v,?_,?_,hPhase,?_⟩
  · simpa only [stieltjesSpectralPoint_im] using hvH
  · simpa only [stieltjesSpectralPoint_im] using hv
  · by_contra hLow
    have hBound := hR (stieltjesSpectralPoint u v) ⟨by simpa only [stieltjesSpectralPoint_im] using hv.le,
      by simpa only [stieltjesSpectralPoint_re] using hReal,le_of_not_gt hLow⟩
    have hHeight := Complex.im_le_norm (stieltjesSpectralPoint u v)
    rw [stieltjesSpectralPoint_im] at hHeight
    linarith only [hBound,hHeight,hvR]

end
end AggarwalHuang
