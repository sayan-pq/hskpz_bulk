import AggarwalHuang.DysonCircularCountResidue
import AggarwalHuang.DysonTwoSaddleResidueBound
import AggarwalHuang.DysonTwoSaddleGaussianFactor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The two-observation kernel residue for a circular contour and a vertical line
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

set_option maxHeartbeats 1000000

theorem dysonCircularEnclosingContour_integral_right_cut_of_primitive {r α u : ℝ}
    (hr : 0<r) (hα : α∈Ioo 0 Real.pi) (hu : u=r*Real.cos α)
    {P H : ℂ → ℂ} (hP : Continuous P) (hH : ∀ z, HasDerivAt H (P z) z) :
    (dysonCircularEnclosingContour hr).integral (fun z => if u<z.re then P z else 0)=
      H (circleMap 0 r α)-H (circleMap 0 r (-α)) := by
  rw [dysonCircularEnclosingContour_integral_right_cut hr hα hu P
    (((continuous_circleMap _ _).mul continuous_const).mul (hP.comp (continuous_circleMap _ _)))]
  let γ : DysonContourArc (-α) α := {
    path := circleMap 0 r
    velocity := fun θ => circleMap 0 r θ*I
    continuousOn_path := (continuous_circleMap _ _).continuousOn
    hasDerivWithinAt_path := fun θ _ => (hasDerivAt_circleMap 0 r θ).hasDerivWithinAt
    intervalIntegrable_velocity := ((continuous_circleMap _ _).mul continuous_const).intervalIntegrable _ _ }
  exact γ.integral_eq_sub_of_primitive (by linarith only [hα.1])
    (fun z _ => hH z) hP.continuousOn

theorem norm_dysonCircular_twoSaddle_phase_residue_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t r α u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hr : 0<r) (hα : α∈Ioo 0 Real.pi)
    (hu₁ : u₁=r*Real.cos α) (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hY : dysonGraphEdge t x u₁ v₁≠dysonGraphEdge t x u₂ v₂) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
      (dysonCircularEnclosingContour hr).integral (fun w => if u₁<w.re then
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0)‖≤2*t/|y₂-y₁| := by
  intro y₁ y₂
  let β := (y₂-y₁)/t
  let κ := (y₁^2-y₂^2)/(2*t)
  let G := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
  let P (w : ℂ) := Complex.exp ((β:ℂ)*w+(κ:ℂ))
  let H (w : ℂ) := P w/(β:ℂ)
  have hβ : β≠0 := div_ne_zero (sub_ne_zero.mpr hY.symm) ht.ne'
  have hH (w : ℂ) : HasDerivAt H (P w) w := by
    have h := ((((hasDerivAt_id w).const_mul (β:ℂ)).add_const (κ:ℂ)).cexp).div_const (β:ℂ)
    convert h using 1 <;>
      simp only [H,P,id_eq,mul_one,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hβ)]
  have hPhase (w : ℂ) : Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w)=P w := by
    rw [finiteDysonPhase_sub_observations x ht.ne']
  have hR := dysonCircularEnclosingContour_integral_right_cut_of_primitive hr hα hu₁
    (P:=P) (H:=H) (by unfold P; fun_prop) hH
  have hNorm (w : ℂ) (hw : w.re=u₁) : ‖G*H w‖≤1/|β| := by
    have hN := norm_exp_twoSaddle_phase_gauge_le_one x ht hv₁ hv₂ hMass₁ hMass₂ w
      (by rw [hw]; simp)
    dsimp only at hN
    have hEq : G*P w=Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w-
        finiteDysonPhase t y₁ x (stieltjesSpectralPoint u₁ v₁)+
        finiteDysonPhase t y₂ x (stieltjesSpectralPoint u₂ v₂)) := by
      rw [←hPhase w]
      unfold G dysonTwoSaddleKernelGauge
      rw [←Complex.exp_add]
      simp only [stieltjesSpectralPoint]
      congr 1
      ring
    change ‖G*(P w/(β:ℂ))‖≤1/|β|
    rw [←mul_div_assoc,norm_div,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (by rw [hEq]; exact hN) (abs_nonneg β)
  have hU := hNorm (circleMap 0 r α) (by rw [re_circleMap_zero,hu₁])
  have hL := hNorm (circleMap 0 r (-α)) (by rw [re_circleMap_zero,Real.cos_neg,hu₁])
  simp_rw [hPhase]
  change ‖G*(dysonCircularEnclosingContour hr).integral (fun w => if u₁<w.re then P w else 0)‖≤_
  rw [hR,mul_sub]
  refine (norm_sub_le _ _).trans ((add_le_add hU hL).trans_eq ?_)
  dsimp only [β]
  rw [abs_div,abs_of_pos ht]
  field_simp [ht.ne',abs_ne_zero.mpr (sub_ne_zero.mpr hY.symm)]
  ring

theorem norm_dysonCircular_twoSaddle_kernelResidue_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t r α u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hr : 0<r) (hα : α∈Ioo 0 Real.pi)
    (hu₁ : u₁=r*Real.cos α) (hX : ∀ i, |x i|<r) (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hY : dysonGraphEdge t x u₁ v₁≠dysonGraphEdge t x u₂ v₂) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
    let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
    let R := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
      (dysonCircularEnclosingContour hr).integral (fun w => if u₁<w.re then Fy w/Fz w else 0)
    ‖R‖≤2*t/|y₂-y₁| ∧ ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)*R‖≤1/|y₂-y₁| := by
  intro y₁ y₂ Fy Fz R
  let Γ := dysonCircularEnclosingContour hr
  have hInside (i : Fin (m+1)) : x i∈Ioo (-r) r := abs_lt.mp (hX i)
  have hab : -r<r := by linarith only [hr]
  have hNoL (i : Fin (m+1)) : (x i:ℂ)∉Γ.lower.path '' Icc (-r) r :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hNoU (i : Fin (m+1)) : (x i:ℂ)∉Γ.upper.path '' Icc (-r) r :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hEq {S : Set ℂ} (hNo : ∀ i, (x i:ℂ)∉S) (w : ℂ) (hw : w∈S) :
      (if u₁<w.re then Fy w/Fz w else 0)=
      (if u₁<w.re then Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0) := by
    split_ifs
    · have hn (i : Fin (m+1)) : w≠(x i:ℂ) := fun he => hNo i (he ▸ hw)
      rw [Complex.exp_sub,exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₁ w hn,
        exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₂ w hn]
    · rfl
  have hInt := Γ.integral_congr hab.le (hEq hNoL) (hEq hNoU)
  have hR : ‖R‖≤2*t/|y₂-y₁| := by
    unfold R
    change ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*Γ.integral _‖≤_
    rw [hInt]
    exact norm_dysonCircular_twoSaddle_phase_residue_le x ht hr hα hu₁ hv₁ hv₂ hMass₁ hMass₂ hY
  refine ⟨hR,?_⟩
  have hNorm : ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)‖=(2*Real.pi*t)⁻¹ := by
    rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_of_pos (by positivity : 0<2*Real.pi*t)]
  rw [norm_mul,hNorm]
  have hPi : Real.pi⁻¹≤1 := inv_le_one_of_one_le₀ (by nlinarith only [Real.pi_gt_three])
  calc
    _ ≤ (2*Real.pi*t)⁻¹*(2*t/|y₂-y₁|) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = Real.pi⁻¹*(1/|y₂-y₁|) := by
      field_simp [Real.pi_ne_zero,ht.ne',abs_ne_zero.mpr (sub_ne_zero.mpr hY.symm)]
    _ ≤ 1*(1/|y₂-y₁|) := mul_le_mul_of_nonneg_right hPi (by positivity)
    _ = _ := one_mul _

end
end AggarwalHuang
