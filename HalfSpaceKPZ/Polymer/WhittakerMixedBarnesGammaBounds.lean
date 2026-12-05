module

public import HalfSpaceKPZ.Polymer.WhittakerGammaDecay
import HalfSpaceKPZ.Polymer.ACQGammaContourBounds
import Mathlib.Analysis.Complex.Liouville

/-! # Positive-strip Gamma bounds for mixed Barnes contour integrals -/

public section

open Real Set Filter Metric

namespace HalfSpaceKPZ.Polymer

private theorem gamma_re_pos_differentiableAt {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro n h
  have h' := congrArg Complex.re h
  simp only [Complex.neg_re,Complex.natCast_re] at h'
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The normalized reciprocal Gamma norm is bounded uniformly to the right
of any given positive vertical line. -/
theorem norm_Gamma_real_div_vertical_le {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) (y : ℝ) :
    ‖Complex.Gamma (u:ℂ)/Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      ‖Complex.Gamma (a:ℂ)/Complex.Gamma ((a:ℂ)+(y:ℂ)*Complex.I)‖ := by
  have hu := ha.trans_le hau
  have hGa : 0 < ‖Complex.Gamma ((a:ℂ)+(y:ℂ)*Complex.I)‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simpa [Complex.mul_re] using ha))
  have hGu : 0 < ‖Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I)‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simpa [Complex.mul_re] using hu))
  have h := norm_Gamma_vertical_div_Gamma_le ha hau y
  simp only [norm_div,Complex.Gamma_ofReal,Complex.norm_of_nonneg (Gamma_pos_of_pos ha).le,
    Complex.norm_of_nonneg (Gamma_pos_of_pos hu).le]
  apply (div_le_div_iff₀ hGu hGa).mpr
  simpa only [mul_comm] using ((div_le_div_iff₀ (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hu)).mp h)

/-- The reciprocal Gamma function has at most its full vertical exponential
rate times a polynomial, uniformly on compact positive real strips. -/
theorem exists_norm_Gamma_inv_add_imag_bound_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ u ∈ Icc a b, ∀ y : ℝ,
      ‖(Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I))⁻¹‖ ≤ C*(1+|y|)^k*exp ((π*|y|)/2) := by
  let c := min a (1/2)
  have hc : 0 < c := lt_min ha (by norm_num)
  have hc₁ : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hGc := Gamma_pos_of_pos hc
  obtain ⟨D,hD,k,hK⟩ := exists_norm_Gamma_add_imag_bound_Icc (a := 1-c) (b := 1-c) (sub_pos.mpr hc₁)
  have hCont : ContinuousOn Real.Gamma (Icc a b) := by
    intro u hu
    exact (Real.differentiableAt_Gamma (fun n h ↦ by linarith [ha.trans_le hu.1,Nat.cast_nonneg (α := ℝ) n])).continuousAt.continuousWithinAt
  obtain ⟨v,hv,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨a,le_rfl,hab⟩ hCont
  have hGv := Gamma_pos_of_pos (ha.trans_le hv.1)
  refine ⟨Gamma c/Gamma v*(D/π),by positivity,k,fun u hu y ↦ ?_⟩
  let z := (c:ℂ)+(y:ℂ)*Complex.I
  have hz : z.re = c := by simp [z,Complex.mul_re]
  have hIm : ((π:ℂ)*z).im = π*y := by simp [z,Complex.mul_im]
  have hRefl : 1-z = ((1-c:ℝ):ℂ)+((-y:ℝ):ℂ)*Complex.I := by unfold z; push_cast; ring
  have hBase : ‖(Complex.Gamma z)⁻¹‖ ≤ (D/π)*(1+|y|)^k*exp ((π*|y|)/2) := by
    rw [Gamma_inv_eq_reflection_in_strip (by rw [hz]; linarith) (by rwa [hz]),norm_div,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg pi_pos.le,hRefl]
    have hSin : ‖Complex.sin ((π:ℂ)*z)‖ ≤ exp (π*|y|) := by
      simpa only [hIm,abs_mul,abs_of_pos pi_pos] using norm_complex_sin_le_exp_abs_im ((π:ℂ)*z)
    have hGamma := hK (1-c) ⟨le_rfl,le_rfl⟩ (-y)
    rw [abs_neg] at hGamma
    calc
      _ ≤ D*(1+|y|)^k*exp (-(π*|y|)/2)*exp (π*|y|)/π := by gcongr
      _ = _ := by
        rw [mul_assoc (D*(1+|y|)^k),← exp_add,show -(π*|y|)/2+π*|y| = (π*|y|)/2 by ring]
        ring
  have hMon := norm_Gamma_real_div_vertical_le hc ((min_le_left _ _).trans hu.1) y
  simp only [div_eq_mul_inv,norm_mul,Complex.Gamma_ofReal,
    Complex.norm_of_nonneg hGc.le,Complex.norm_of_nonneg (Gamma_pos_of_pos (ha.trans_le hu.1)).le] at hMon
  calc
    _ ≤ Gamma c/Gamma v*‖(Complex.Gamma z)⁻¹‖ := by
      rw [mul_comm (Gamma c/Gamma v),← mul_div_assoc,le_div_iff₀ hGv]
      exact (mul_le_mul_of_nonneg_left (hMin hu) (norm_nonneg _)).trans (by simpa only [z,mul_comm] using hMon)
    _ ≤ _ := by
      have hNonneg : 0 ≤ Gamma c/Gamma v := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBase hNonneg

private theorem verticalBound_boundedImagShift {f : ℂ → ℂ} {a b M D p : ℝ} {k : ℕ}
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ u ∈ Icc a b, ∀ y : ℝ, ‖f ((u:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^k*exp (p*|y|))
    {z : ℂ} (hz : z.re ∈ Icc a b) (hi : |z.im| ≤ M) (y : ℝ) :
    ‖f (z+(y:ℂ)*Complex.I)‖ ≤ (D*(1+M)^k*exp (|p| * M))*(1+|y|)^k*exp (p*|y|) := by
  have hZ : z+(y:ℂ)*Complex.I = (z.re:ℂ)+((z.im+y:ℝ):ℂ)*Complex.I := by
    nth_rw 1 [← Complex.re_add_im z]
    push_cast
    ring
  have hPoly : 1+|z.im+y| ≤ (1+M)*(1+|y|) := by
    nlinarith [abs_add_le z.im y,abs_nonneg y,mul_nonneg hM (abs_nonneg y)]
  have hDiff : |(|z.im+y|-|y|)| ≤ M := by
    exact (abs_abs_sub_abs_le_abs_sub (z.im+y) y).trans (by rwa [add_sub_cancel_right])
  have hExp : p*|z.im+y| ≤ p*|y|+|p| * M := by
    have hProd : p*(|z.im+y|-|y|) ≤ |p| * M := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hDiff (abs_nonneg _))
    linarith
  rw [hZ]
  refine (h _ hz _).trans ?_
  calc
    _ ≤ D*((1+M)*(1+|y|))^k*exp (p*|y|+|p| * M) := by gcongr
    _ = _ := by rw [mul_pow,exp_add]; ring

/-- A bounded complex shift on a compact positive strip preserves the
vertical exponential rate of Gamma. -/
theorem exists_norm_Gamma_complex_shift_bound {a b M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ M → ∀ y : ℝ,
      ‖Complex.Gamma (z+(y:ℂ)*Complex.I)‖ ≤ C*(1+|y|)^k*exp (-(π*|y|)/2) := by
  obtain ⟨D,hD,k,hK⟩ := exists_norm_Gamma_add_imag_bound_Icc (b := b) ha
  refine ⟨D*(1+M)^k*exp (|-(π/2)| * M),by positivity,k,fun z hz hi y ↦ ?_⟩
  have hB := verticalBound_boundedImagShift (p := -(π/2)) hM hD.le
    (fun u hu y ↦ by simpa only [div_mul_eq_mul_div,neg_mul,neg_div] using hK u hu y) hz hi y
  simpa only [div_mul_eq_mul_div,neg_mul,neg_div] using hB

/-- A bounded complex shift on a compact positive strip preserves the
vertical exponential rate of reciprocal Gamma. -/
theorem exists_norm_Gamma_inv_complex_shift_bound {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ M → ∀ y : ℝ,
      ‖(Complex.Gamma (z+(y:ℂ)*Complex.I))⁻¹‖ ≤ C*(1+|y|)^k*exp ((π*|y|)/2) := by
  obtain ⟨D,hD,k,hK⟩ := exists_norm_Gamma_inv_add_imag_bound_Icc ha hab
  refine ⟨D*(1+M)^k*exp (|π/2| * M),by positivity,k,fun z hz hi y ↦ ?_⟩
  have hB := verticalBound_boundedImagShift (f := fun w ↦ (Complex.Gamma w)⁻¹) (p := π/2) hM hD.le
    (fun u hu y ↦ by simpa only [div_mul_eq_mul_div] using hK u hu y) hz hi y
  simpa only [div_mul_eq_mul_div] using hB

/-- The complex derivative of Gamma has the same uniform decay on compact
positive strips. Cauchy's estimate uses a circle of radius half the lower
real-part bound. -/
theorem exists_norm_deriv_Gamma_complex_shift_bound {a b M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ M → ∀ y : ℝ,
      ‖deriv Complex.Gamma (z+(y:ℂ)*Complex.I)‖ ≤ C*(1+|y|)^k*exp (-(π*|y|)/2) := by
  let R := a/2
  have hR : 0 < R := half_pos ha
  obtain ⟨D,hD,k,hK⟩ := exists_norm_Gamma_complex_shift_bound (a := R) (b := b+R) (M := M+R) hR
    (add_nonneg hM hR.le)
  refine ⟨D/R,by positivity,k,fun z hz hi y ↦ ?_⟩
  let w := z+(y:ℂ)*Complex.I
  have hRe : w.re = z.re := by simp [w,Complex.mul_re]
  have hClosed (v : ℂ) (hv : v ∈ closedBall w R) : v.re ∈ Icc R (b+R) := by
    have h := (Complex.abs_re_le_norm (v-w)).trans (by simpa only [mem_closedBall,dist_eq_norm] using hv)
    rw [Complex.sub_re,hRe,abs_le] at h
    constructor <;> unfold R at * <;> linarith [hz.1,hz.2,h.1,h.2]
  have hDiff : DifferentiableOn ℂ Complex.Gamma (closure (ball w R)) := by
    rw [closure_ball _ hR.ne']
    exact fun v hv ↦ (gamma_re_pos_differentiableAt (hR.trans_le (hClosed v hv).1)).differentiableWithinAt
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hDiff.diffContOnCl
    (C := D*(1+|y|)^k*exp (-(π*|y|)/2)) (fun v hv ↦ ?_)
  · exact hC.trans_eq (by ring)
  · let u := v-(y:ℂ)*Complex.I
    have hIm : u.im = z.im+(v-w).im := by
      simp only [u,w,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero]
      ring
    have hI : |(v-w).im| ≤ R := (Complex.abs_im_le_norm (v-w)).trans
      (by simpa only [mem_sphere,dist_eq_norm] using (le_of_eq hv : dist v w ≤ R))
    have hU : u.re ∈ Icc R (b+R) := by
      simpa [u,Complex.mul_re] using hClosed v (sphere_subset_closedBall hv)
    have h := hK u hU (by rw [hIm]; exact (abs_add_le _ _).trans (add_le_add hi hI)) y
    simpa only [u,sub_add_cancel] using h

end HalfSpaceKPZ.Polymer
