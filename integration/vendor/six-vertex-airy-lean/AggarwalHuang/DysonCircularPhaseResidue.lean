import AggarwalHuang.DysonPhaseQuantileMass
import AggarwalHuang.DysonCenteredKernelPhase
import AggarwalHuang.DysonVerticalContourShift

/-!
# The right-arc residue of the deformed count contour
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

theorem circleMap_zero_cartesian (r θ : ℝ) :
    circleMap 0 r θ = ((r*Real.cos θ:ℝ):ℂ)+((r*Real.sin θ:ℝ):ℂ)*I := by
  rw [circleMap_zero,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  push_cast
  ring

theorem re_circleMap_zero (r θ : ℝ) : (circleMap 0 r θ).re = r*Real.cos θ := by
  rw [circleMap_zero_cartesian]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]

theorem im_circleMap_zero (r θ : ℝ) : (circleMap 0 r θ).im = r*Real.sin θ := by
  rw [circleMap_zero_cartesian]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add]

theorem differentiable_gaussianInverseHeatIntegrand (p : Polynomial ℂ) (t y : ℝ) :
    Differentiable ℂ (gaussianInverseHeatIntegrand p t y) := by
  unfold gaussianInverseHeatIntegrand
  have hp : Differentiable ℂ (fun w : ℂ => p.eval w) := p.differentiable
  fun_prop

theorem continuous_gaussianInverseHeatIntegrand_deriv (p : Polynomial ℂ) (t y : ℝ) :
    Continuous (deriv (gaussianInverseHeatIntegrand p t y)) := by
  apply Differentiable.continuous (𝕜 := ℂ)
  rw [← differentiableOn_univ]
  exact (differentiable_gaussianInverseHeatIntegrand p t y).differentiableOn.deriv isOpen_univ

theorem gaussianInverseHeatIntegrand_ne_zero_of_not_start {n : ℕ}
    (x : Fin n → ℝ) (t y : ℝ) (z : ℂ) (hz : ∀ i, z ≠ (x i:ℂ)) :
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y z ≠ 0 := by
  unfold gaussianInverseHeatIntegrand dysonStartingPolynomial
  exact mul_ne_zero (Lagrange.eval_nodal_not_at_node (fun i _ => hz i)) (Complex.exp_ne_zero _)

theorem hasDerivAt_finiteDysonPhase {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0<t)
    (y : ℝ) (z : ℂ) (hz : ∀ i, z-(x i:ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (finiteDysonPhase t y x) ((z-(y:ℂ))/(t:ℂ)+∑ i, (z-(x i:ℂ))⁻¹) z := by
  have hQ := (((hasDerivAt_id z).sub_const (y:ℂ)).pow 2).div_const ((2*t:ℝ):ℂ)
  have hL (i : Fin n) :
      HasDerivAt (fun w => Complex.log (w-(x i:ℂ))) (z-(x i:ℂ))⁻¹ z := by
    simpa only [id_eq, mul_one, Function.comp_def] using
      (Complex.hasDerivAt_log (hz i)).comp z ((hasDerivAt_id z).sub_const (x i:ℂ))
  have hS := HasDerivAt.fun_sum (fun i (_ : i∈Finset.univ) => hL i)
  unfold finiteDysonPhase
  convert hQ.add hS using 1
  · rfl
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,id_eq]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

theorem deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0<t) (y : ℝ) (z : ℂ)
    (hz : ∀ i, z-(x i:ℂ) ∈ Complex.slitPlane) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    (F z)⁻¹*deriv F z = (z-(y:ℂ))/(t:ℂ)+∑ i, (z-(x i:ℂ))⁻¹ := by
  intro F
  have hExp (w : ℂ) (hw : ∀ i, w-(x i:ℂ) ∈ Complex.slitPlane) :
      F w = Complex.exp (finiteDysonPhase t y x w) := by
    rw [exp_finiteDysonPhase_eq x t y w
      (fun i => sub_ne_zero.mp (Complex.slitPlane_ne_zero (hw i)))]
    unfold F gaussianInverseHeatIntegrand
    ring
  have hNear : ∀ᶠ w in 𝓝 z, ∀ i, w-(x i:ℂ) ∈ Complex.slitPlane := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_sub_right (x i:ℂ)).continuousAt
      (Complex.isOpen_slitPlane.mem_nhds (hz i))
  have hEq : F =ᶠ[𝓝 z] fun w => Complex.exp (finiteDysonPhase t y x w) :=
    hNear.mono hExp
  have hD := ((hasDerivAt_finiteDysonPhase x ht y z hz).cexp).congr_of_eventuallyEq hEq
  rw [hD.deriv,← hExp z hz,← mul_assoc,
    inv_mul_cancel₀ (gaussianInverseHeatIntegrand_ne_zero_of_not_start x t y z
      (fun i => sub_ne_zero.mp (Complex.slitPlane_ne_zero (hz i)))),one_mul]

theorem finiteDysonPhase_conj {n : ℕ} (x : Fin n → ℝ) (t y : ℝ) (z : ℂ)
    (hz : ∀ i, z-(x i:ℂ) ∈ Complex.slitPlane) :
    finiteDysonPhase t y x (conj z) = conj (finiteDysonPhase t y x z) := by
  unfold finiteDysonPhase
  rw [map_add,map_div₀,map_pow,map_sub,Complex.conj_ofReal,map_sum]
  simp only [Complex.conj_ofReal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (hz i)),map_sub,Complex.conj_ofReal]

theorem circleMap_zero_neg (r θ : ℝ) :
    circleMap 0 r (-θ)=conj (circleMap 0 r θ) := by
  simp only [circleMap_zero_cartesian,Real.sin_neg,Real.cos_neg,mul_neg,Complex.ofReal_neg,
    map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

theorem dyson_circle_rightArc_mem_slitPlane {n : ℕ} (x : Fin n → ℝ)
    {r α θ : ℝ} (hr : 0<r) (hα : α<Real.pi) (hX : ∀ i, x i<r)
    (hθ : θ∈Icc (-α) α) (i : Fin n) :
    circleMap 0 r θ-(x i:ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases lt_trichotomy θ 0 with h | rfl | h
  · refine Or.inr ?_
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero,im_circleMap_zero]
    apply mul_ne_zero hr.ne'
    have hn := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [hθ.1])
    rw [Real.sin_neg] at hn
    linarith
  · refine Or.inl ?_
    rw [Complex.sub_re,Complex.ofReal_re,re_circleMap_zero,Real.cos_zero,mul_one]
    exact sub_pos.mpr (hX i)
  · refine Or.inr ?_
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero,im_circleMap_zero]
    exact mul_ne_zero hr.ne' (Real.sin_pos_of_pos_of_lt_pi h (hθ.2.trans_lt hα)).ne'

/-- The normalized residue derivative integrates along the right arc to
twice the imaginary phase at the upper endpoint. -/
theorem integral_circle_rightArc_phase_residue {n : ℕ}
    (x : Fin n → ℝ) {t r α : ℝ} (ht : 0<t) (hr : 0<r)
    (hα : α∈Ioo 0 Real.pi) (hX : ∀ i, |x i|<r) (y : ℝ) :
    let Z := circleMap (0:ℂ) r
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    (∫ θ : ℝ in -α..α, (Z θ*I)*((F (Z θ))⁻¹*deriv F (Z θ))) =
      (((2*(finiteDysonPhase t y x (Z α)).im:ℝ):ℂ)*I) := by
  intro Z F
  have hS (θ : ℝ) (hθ : θ∈Icc (-α) α) (i : Fin n) : Z θ-(x i:ℂ) ∈ Complex.slitPlane :=
    dyson_circle_rightArc_mem_slitPlane x hr hα.2 (fun i => (abs_lt.mp (hX i)).2) hθ i
  have hF (θ : ℝ) : F (Z θ) ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    have hN : ‖Z θ‖=r := by simp [Z,abs_of_pos hr]
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hN
    exact (hX i).ne hN
  have hC : Continuous (fun θ : ℝ => (Z θ*I)*((F (Z θ))⁻¹*deriv F (Z θ))) := by
    have hZ := continuous_circleMap (0:ℂ) r
    have hCF : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
    have hCD : Continuous (deriv F) := continuous_gaussianInverseHeatIntegrand_deriv _ _ _
    exact (hZ.mul continuous_const).mul (((hCF.comp hZ).inv₀ hF).mul (hCD.comp hZ))
  have hD (θ : ℝ) (hθ : θ∈[[(-α),α]]) :
      HasDerivAt (fun q : ℝ => finiteDysonPhase t y x (Z q))
        ((Z θ*I)*((F (Z θ))⁻¹*deriv F (Z θ))) θ := by
    rw [uIcc_of_le (by linarith [hα.1] : -α≤α)] at hθ
    rw [deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv x ht y (Z θ) (hS θ hθ)]
    have h := (hasDerivAt_finiteDysonPhase x ht y (Z θ) (hS θ hθ)).scomp θ
      (hasDerivAt_circleMap (0:ℂ) r θ)
    simpa only [Function.comp_def, smul_eq_mul, Z] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hC.intervalIntegrable _ _)]
  have hN : Z (-α)=conj (Z α) := circleMap_zero_neg r α
  rw [hN,finiteDysonPhase_conj x t y (Z α) (hS α ⟨by linarith [hα.1],le_rfl⟩)]
  apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;> ring

end
end AggarwalHuang
