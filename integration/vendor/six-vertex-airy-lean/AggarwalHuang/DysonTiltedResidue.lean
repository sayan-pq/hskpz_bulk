import AggarwalHuang.DysonCircularPhaseResidue
import AggarwalHuang.DysonTiltedEnclosingContour

/-!
# The residue on the straight right-hand pieces of a tilted contour
-/

namespace AggarwalHuang

open Set Complex MeasureTheory
open scoped ComplexConjugate Interval

noncomputable section

/-- The derivative residue on the two tilted right-hand pieces is
twice the imaginary phase at the upper crossing. -/
theorem dysonTilted_rightArc_phase_residue {n : ℕ}
    (x : Fin n → ℝ) {t u b κ : ℝ} (ht : 0<t) (hu : u≤b)
    (hX : ∀ i, x i<u) (y : ℝ) :
    let U (q : ℝ) := (q:ℂ)+((κ*(b-q):ℝ):ℂ)*I
    let L (q : ℝ) := (q:ℂ)-((κ*(b-q):ℝ):ℂ)*I
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    (∫ q : ℝ in u..b, ((1:ℂ)+(κ:ℂ)*I)*((F (L q))⁻¹*deriv F (L q)))-
      (∫ q : ℝ in u..b, ((1:ℂ)-(κ:ℂ)*I)*((F (U q))⁻¹*deriv F (U q))) =
      (((2*(finiteDysonPhase t y x (U u)).im:ℝ):ℂ)*I) := by
  intro U L F
  have hDU (q : ℝ) : HasDerivAt U ((1:ℂ)-(κ:ℂ)*I) q := by
    have h := (hasDerivAt_id q).ofReal_comp.add
      (((((hasDerivAt_id q).const_sub b).const_mul κ).ofReal_comp).mul_const I)
    convert h using 1
    · rfl
    · simp [sub_eq_add_neg]
  have hDL (q : ℝ) : HasDerivAt L ((1:ℂ)+(κ:ℂ)*I) q := by
    have h := (hasDerivAt_id q).ofReal_comp.sub
      (((((hasDerivAt_id q).const_sub b).const_mul κ).ofReal_comp).mul_const I)
    convert h using 1
    · rfl
    · simp
  have hSlit (q : ℝ) (hq : q∈Icc u b) (sgn : ℝ) (i : Fin n) :
      ((q:ℂ)+((sgn*κ*(b-q):ℝ):ℂ)*I)-(x i:ℂ)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.2
    left
    simpa only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
        using sub_pos.mpr ((hX i).trans_le hq.1)
  have hSU (q : ℝ) (hq : q∈Icc u b) (i : Fin n) : U q-(x i:ℂ)∈Complex.slitPlane := by
    simpa only [one_mul,U] using hSlit q hq 1 i
  have hSL (q : ℝ) (hq : q∈Icc u b) (i : Fin n) : L q-(x i:ℂ)∈Complex.slitPlane := by
    simpa only [neg_one_mul,neg_mul,one_mul,Complex.ofReal_neg,← sub_eq_add_neg,L]
      using hSlit q hq (-1) i
  have hFTC {W : ℝ → ℂ} {d : ℂ} (hW : ∀ q, HasDerivAt W d q)
      (hWS : ∀ q∈Icc u b, ∀ i, W q-(x i:ℂ)∈Complex.slitPlane) :
      (∫ q : ℝ in u..b, d*((F (W q))⁻¹*deriv F (W q)))=
        finiteDysonPhase t y x (W b)-finiteDysonPhase t y x (W u) := by
    have hWC : Continuous W := continuous_iff_continuousAt.mpr (fun q => (hW q).continuousAt)
    have hD (q : ℝ) (hq : q∈[[u,b]]) : HasDerivAt (fun s : ℝ => finiteDysonPhase t y x (W s))
        (d*((F (W q))⁻¹*deriv F (W q))) q := by
      rw [uIcc_of_le hu] at hq
      rw [deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv x ht y (W q) (hWS q hq)]
      simpa only [Function.comp_def, smul_eq_mul] using
        (hasDerivAt_finiteDysonPhase x ht y (W q) (hWS q hq)).scomp q (hW q)
    have hNe (q : ℝ) (hq : q∈Icc u b) : F (W q)≠0 :=
      gaussianInverseHeatIntegrand_ne_zero_of_not_start x t y (W q)
        (fun i => sub_ne_zero.mp (Complex.slitPlane_ne_zero (hWS q hq i)))
    have hFC : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
    have hFDC : Continuous (deriv F) := continuous_gaussianInverseHeatIntegrand_deriv _ _ _
    have hCont : ContinuousOn (fun q : ℝ => d*((F (W q))⁻¹*deriv F (W q))) (Icc u b) :=
      continuousOn_const.mul (((hFC.comp hWC).continuousOn.inv₀ hNe).mul (hFDC.comp hWC).continuousOn)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (hCont.intervalIntegrable_of_Icc hu)
  rw [hFTC hDL hSL,hFTC hDU hSU]
  have hEnd : L b=U b := by simp [L,U]
  rw [hEnd]
  have hConj : L u=conj (U u) := by
    simp only [L,U,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,sub_eq_add_neg]
  rw [hConj,finiteDysonPhase_conj x t y (U u) (hSU u ⟨le_rfl,hu⟩)]
  apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;> ring

end
end AggarwalHuang
