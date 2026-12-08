import AggarwalHuang.ExponentialLogPrimitiveInfinity

/-! # The exponential residue primitive has a proved bound on every fixed right-real strip -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem norm_exp_neg_div_le_one_of_re_ge_one {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.exp (-z)/z‖ ≤ 1 := by
  have hN : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (hz.trans (Complex.re_le_norm z))
  have hE : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hz])
  rw [norm_div,Complex.norm_exp,Complex.neg_re]
  apply (div_le_one hN).mpr
  exact hE.trans (hz.trans (Complex.re_le_norm z))

theorem norm_exponentialLogPrimitive_sub_real_le_abs_im {z : ℂ} (hz : 1 ≤ z.re) :
    ‖exponentialLogPrimitive z-exponentialLogPrimitive (z.re:ℂ)‖ ≤ |z.im| := by
  let W (y : ℝ) := (z.re:ℂ)+(y:ℂ)*I
  let F (y : ℝ) := exponentialLogPrimitive (W y)
  have hRe (y : ℝ) : (W y).re=z.re := by simp [W]
  have hD (y : ℝ) : HasDerivAt F (I*(Complex.exp (-(W y))/(W y))) y := by
    have hWU : W y ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hRe];linarith only [hz]))
    have hDW : HasDerivAt W I y := by
      simpa only [W,Complex.ofReal_one,one_mul] using
        ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (z.re:ℂ)
    simpa only [F,smul_eq_mul] using (hasDerivAt_exponentialLogPrimitive hWU).scomp y hDW
  have hB (y : ℝ) : ‖I*(Complex.exp (-(W y))/(W y))‖ ≤ 1 := by
    rw [norm_mul,norm_I,one_mul]
    exact norm_exp_neg_div_le_one_of_re_ge_one (by rw [hRe];exact hz)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y (_ : y ∈ (univ : Set ℝ)) => (hD y).hasDerivWithinAt)
    (fun y (_ : y ∈ (univ : Set ℝ)) => hB y) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ (0:ℝ)) (mem_univ z.im)
  simpa only [F,W,Complex.re_add_im,Complex.ofReal_zero,zero_mul,add_zero,one_mul,
    sub_zero,Real.norm_eq_abs] using h

theorem exists_exponentialDoublePolePrimitiveDeriv_right_halfPlane_bound :
    ∃ R M : ℝ,1 ≤ R ∧ 0 ≤ M ∧ ∀ z : ℂ,R ≤ z.re →
      ‖exponentialDoublePolePrimitiveDeriv z‖ ≤ M+|z.im| := by
  obtain ⟨R,M,hR,hM,hBound⟩ := exists_exponentialLogPrimitive_real_tail_bound
  refine ⟨R,M+1,hR,by linarith only [hM],?_⟩
  intro z hz
  have hE := norm_exponentialLogPrimitive_sub_real_le_abs_im (hR.trans hz)
  have hER := hBound z.re hz
  have hTri := norm_add_le (exponentialLogPrimitive z-exponentialLogPrimitive (z.re:ℂ))
    (exponentialLogPrimitive (z.re:ℂ))
  rw [sub_add_cancel] at hTri
  have hExp := norm_exp_neg_div_le_one_of_re_ge_one (hR.trans hz)
  have hF := norm_sub_le (-exponentialLogPrimitive z) (Complex.exp (-z)/z)
  rw [norm_neg] at hF
  change ‖exponentialDoublePolePrimitiveDeriv z‖ ≤ M+1+|z.im|
  change ‖exponentialDoublePolePrimitiveDeriv z‖ ≤ _ at hF
  linarith only [hE,hER,hTri,hExp,hF]

theorem exists_exponentialDoublePolePrimitiveDeriv_right_strip_bound {B : ℝ} (hB : 0 ≤ B) :
    ∃ R M : ℝ,1 ≤ R ∧ 0 ≤ M ∧ ∀ z : ℂ,R ≤ z.re → |z.im| ≤ B →
      ‖exponentialDoublePolePrimitiveDeriv z‖ ≤ M := by
  obtain ⟨R,M,hR,hM,hBound⟩ := exists_exponentialDoublePolePrimitiveDeriv_right_halfPlane_bound
  refine ⟨R,M+B,hR,add_nonneg hM hB,?_⟩
  intro z hz hIm
  exact (hBound z hz).trans (add_le_add_left hIm M)

end
end AggarwalHuang
