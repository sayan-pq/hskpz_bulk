import AggarwalHuang.DysonCircularKernelResidueGlobal
import AggarwalHuang.VerticalGraphDoublePole

/-!
# Uniform circular residues at coincident and separated observations

An entire phase difference has the same integral on the circular cap
and its vertical chord. The two-saddle gauge contracts along this chord,
giving a bound by its length even when the observations coincide.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

set_option maxHeartbeats 1000000

theorem norm_dysonCircular_twoSaddle_phase_residue_uniform_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t r α u₁ v₁ u₂ v₂ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hα : α ∈ Ioo 0 Real.pi)
    (hu₁ : u₁=r*Real.cos α) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
      (dysonCircularEnclosingContour hr).integral (fun w => if u₁ < w.re then
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0)‖ ≤ 2*r := by
  intro y₁ y₂
  let β := (y₂-y₁)/t
  let κ := (y₁^2-y₂^2)/(2*t)
  let G := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
  let P (w : ℂ) := Complex.exp ((β:ℂ)*w+(κ:ℂ))
  let H (w : ℂ) := if β=0 then Complex.exp (κ:ℂ)*w else P w/(β:ℂ)
  have hH (w : ℂ) : HasDerivAt H (P w) w := by
    by_cases hβ : β=0
    · simpa [H,P,hβ] using
        (hasDerivAt_id w).const_mul (Complex.exp (κ:ℂ))
    · have h := ((((hasDerivAt_id w).const_mul (β:ℂ)).add_const (κ:ℂ)).cexp).div_const (β:ℂ)
      convert h using 1 <;>
        simp [H,P,hβ,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hβ)]
  have hP : Continuous P := by unfold P; fun_prop
  have hPhase (w : ℂ) :
      Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w)=P w := by
    rw [finiteDysonPhase_sub_observations x ht.ne']
  have hNorm (w : ℂ) (hw : w.re=u₁) : ‖G*P w‖ ≤ 1 := by
    have h := norm_exp_twoSaddle_phase_gauge_le_one x ht hv₁ hv₂ hMass₁ hMass₂ w
      (by rw [hw]; simp)
    dsimp only at h
    have hEq : G*P w=Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w-
        finiteDysonPhase t y₁ x (stieltjesSpectralPoint u₁ v₁)+
        finiteDysonPhase t y₂ x (stieltjesSpectralPoint u₂ v₂)) := by
      rw [← hPhase w]
      unfold G dysonTwoSaddleKernelGauge
      rw [← Complex.exp_add]
      simp only [stieltjesSpectralPoint]
      congr 1
      ring
    rw [hEq]
    exact h
  let A := r*Real.sin α
  have hA : 0 ≤ A := mul_nonneg hr.le (Real.sin_nonneg_of_mem_Icc ⟨hα.1.le,hα.2.le⟩)
  have hAr : A ≤ r := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.sin_le_one α) hr.le
  let γ := (VerticalGraph.vertical u₁).arc (-A) A
  have hUpper : circleMap 0 r α=γ.path A := by
    apply Complex.ext
    · simpa only [γ,VerticalGraph.arc,VerticalGraph.vertical,verticalLinePoint,Complex.add_re,
        Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        zero_mul,mul_zero,sub_zero,add_zero,re_circleMap_zero] using hu₁.symm
    · simp only [γ,VerticalGraph.arc,VerticalGraph.vertical,verticalLinePoint,Complex.add_im,
        Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
        zero_mul,mul_one,add_zero,zero_add,im_circleMap_zero,A]
  have hLower : circleMap 0 r (-α)=γ.path (-A) := by
    apply Complex.ext
    · simpa only [γ,VerticalGraph.arc,VerticalGraph.vertical,verticalLinePoint,Complex.add_re,
        Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        zero_mul,mul_zero,sub_zero,add_zero,re_circleMap_zero,Real.cos_neg] using hu₁.symm
    · simp only [γ,VerticalGraph.arc,VerticalGraph.vertical,verticalLinePoint,Complex.add_im,
        Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
        zero_mul,mul_one,add_zero,zero_add,im_circleMap_zero,A,Real.sin_neg,mul_neg]
  have hChord : γ.integral P=H (γ.path A)-H (γ.path (-A)) :=
    γ.integral_eq_sub_of_primitive (by linarith only [hA]) (fun w _ => hH w) hP.continuousOn
  have hCircle := dysonCircularEnclosingContour_integral_right_cut_of_primitive hr hα hu₁ hP hH
  simp_rw [hPhase]
  change ‖G*(dysonCircularEnclosingContour hr).integral (fun w => if u₁ < w.re then P w else 0)‖ ≤ _
  rw [hCircle,hUpper,hLower,← hChord]
  change ‖G*(∫ a in -A..A,(I:ℂ)*P (verticalLinePoint u₁ a))‖ ≤ 2*r
  rw [← intervalIntegral.integral_const_mul]
  have hInt : ‖∫ a in -A..A,G*(I*P (verticalLinePoint u₁ a))‖ ≤ 1*|A-(-A)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro a _
    have hRe : (verticalLinePoint u₁ a).re=u₁ := by
      simp [verticalLinePoint]
    calc
      ‖G*(I*P (verticalLinePoint u₁ a))‖=‖I‖*‖G*P (verticalLinePoint u₁ a)‖ := by
        rw [← norm_mul]
        congr 1
        ring
      _ ≤ 1 := by rw [Complex.norm_I,one_mul]; exact hNorm _ hRe
  have hLength : |A-(-A)|=2*A := by
    rw [abs_of_nonneg (by linarith only [hA])]
    ring
  rw [hLength,one_mul] at hInt
  exact hInt.trans (by linarith only [hAr])

theorem norm_dysonCircular_twoSaddle_phase_residue_uniform_le_global {m : ℕ}
    (x : Fin (m+1) → ℝ) {t r u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
      (dysonCircularEnclosingContour hr).integral (fun w => if u₁ < w.re then
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0)‖ ≤ 2*r := by
  intro y₁ y₂
  by_cases hRight : r ≤ u₁
  · rw [dysonCircularEnclosingContour_integral_right_cut_eq_zero_of_right hr hRight]
    simp only [mul_zero,norm_zero]
    positivity
  by_cases hLeft : u₁ ≤ -r
  · have hP : Differentiable ℂ (fun w =>
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w)) := by
      simp_rw [finiteDysonPhase_sub_observations x ht.ne']
      fun_prop
    rw [dysonCircularEnclosingContour_integral_right_cut_eq_zero_of_left hr hLeft hP]
    simp only [mul_zero,norm_zero]
    positivity
  have hRatio : -1 < u₁/r ∧ u₁/r < 1 := by
    constructor
    · apply (lt_div_iff₀ hr).mpr
      linarith only [not_le.mp hLeft]
    · exact (div_lt_one hr).mpr (not_le.mp hRight)
  let α := Real.arccos (u₁/r)
  have hα : α ∈ Ioo 0 Real.pi := by
    constructor
    · exact Real.arccos_pos.mpr hRatio.2
    · have h := Real.strictAntiOn_arccos (show (-1:ℝ) ∈ Icc (-1) 1 by norm_num)
        (show u₁/r ∈ Icc (-1) 1 from ⟨hRatio.1.le,hRatio.2.le⟩) hRatio.1
      simpa only [Real.arccos_neg_one] using h
  have hu₁ : u₁=r*Real.cos α := by
    rw [Real.cos_arccos hRatio.1.le hRatio.2.le]
    field_simp
  exact norm_dysonCircular_twoSaddle_phase_residue_uniform_le x ht hr hα hu₁ hv₁ hv₂ hMass₁ hMass₂

theorem norm_dysonCircular_twoSaddle_kernelResidue_uniform_le_global {m : ℕ} (x : Fin (m+1) → ℝ)
    {t r u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hr : 0<r)
    (hX : ∀ i, |x i|<r) (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
    let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
    let R := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
      (dysonCircularEnclosingContour hr).integral (fun w => if u₁<w.re then Fy w/Fz w else 0)
    ‖R‖≤2*r ∧ ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)*R‖≤r/t := by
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
  have hR : ‖R‖≤2*r := by
    unfold R
    change ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*Γ.integral _‖≤_
    rw [hInt]
    exact norm_dysonCircular_twoSaddle_phase_residue_uniform_le_global x ht hr hv₁ hv₂ hMass₁ hMass₂
  refine ⟨hR,?_⟩
  have hNorm : ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)‖=(2*Real.pi*t)⁻¹ := by
    rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_of_pos (by positivity : 0<2*Real.pi*t)]
  rw [norm_mul,hNorm]
  have hPi : Real.pi⁻¹≤1 := inv_le_one_of_one_le₀ (by nlinarith only [Real.pi_gt_three])
  calc
    _ ≤ (2*Real.pi*t)⁻¹*(2*r) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = Real.pi⁻¹*(r/t) := by field_simp [Real.pi_ne_zero,ht.ne']
    _ ≤ 1*(r/t) := mul_le_mul_of_nonneg_right hPi (by positivity)
    _ = _ := one_mul _

end
end AggarwalHuang
