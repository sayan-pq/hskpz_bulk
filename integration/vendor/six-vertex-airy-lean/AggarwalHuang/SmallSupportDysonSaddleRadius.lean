import AggarwalHuang.SmallSupportDysonDensityBounds

/-!
# Tight radius bounds at normalized small-support Dyson saddles
-/

namespace AggarwalHuang

open Set Complex

noncomputable section

private theorem exists_ge_of_sum_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {f g : ι → ℝ} (h : (∑ i, f i)=∑ i, g i) : ∃ i, g i≤f i := by
  classical
  by_contra! hh
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hh i)).ne h

/-- The normalized mass equation places the complex saddle within the
support radius of the unit circle. -/
theorem smallSupport_dysonSaddle_norm_bounds {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hv : 0<v)
    (hM : dysonHeightMass x u v=criticalCount m) :
    ‖(u:ℂ)+(v:ℂ)*I‖∈Icc (99/100:ℝ) (101/100) := by
  let z := (u:ℂ)+(v:ℂ)*I
  let D (i : Fin (m+1)) := dysonDistanceSq (u-x i) v
  have hPos (i : Fin (m+1)) : 0<D i :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hSum : (∑ i, (D i)⁻¹)=∑ _i : Fin (m+1), (1:ℝ) := by
    simpa only [D,dysonHeightMass,criticalCount,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
      using hM
  obtain ⟨i,hi⟩ := exists_ge_of_sum_eq hSum
  obtain ⟨j,hj⟩ := exists_ge_of_sum_eq hSum.symm
  have hDi : D i≤1 := by
    by_contra! h'
    have hinv : (D i)⁻¹<1 := by
      simpa only [inv_one] using inv_strictAnti₀ zero_lt_one h'
    exact hi.not_gt hinv
  have hDj : 1≤D j := by
    by_contra! h'
    have hinv : 1<(D j)⁻¹ := by
      simpa only [inv_one] using inv_strictAnti₀ (hPos j) h'
    exact hj.not_gt hinv
  have hEq (k : Fin (m+1)) : ‖z-(x k:ℂ)‖^2=D k := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z,D,dysonDistanceSq,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,pow_two]
  have hNi : ‖z-(x i:ℂ)‖≤1 := by nlinarith only [hEq i,hDi,norm_nonneg (z-(x i:ℂ))]
  have hNj : 1≤‖z-(x j:ℂ)‖ := by nlinarith only [hEq j,hDj,norm_nonneg (z-(x j:ℂ))]
  have hUp : ‖z‖≤‖z-(x i:ℂ)‖+|x i| := by
    have h := norm_add_le (z-(x i:ℂ)) (x i:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  have hLow : ‖z-(x j:ℂ)‖≤‖z‖+|x j| := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using norm_sub_le z (x j:ℂ)
  exact ⟨by linarith only [hNj,hLow,hx j],by linarith only [hNi,hUp,hx i]⟩

/-- Small-height saddles on the right have the horizontal separation
needed to attach a macroscopic circular ascent arc. -/
theorem smallSupport_dysonRightSaddle_bounds {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) :
    u∈Icc (49/50:ℝ) (101/100) ∧
      (9/10:ℝ)≤Real.sqrt ((u-1/16+v/2)^2+(1/8:ℝ)^2) := by
  have hN := smallSupport_dysonSaddle_norm_bounds hx hv hM
  let z := (u:ℂ)+(v:ℂ)*I
  have hEq : ‖z‖^2=u^2+v^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two]
  have hLow : (49/50:ℝ)≤u := by
    have hSq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) hN.1 2
    have hV := pow_le_pow_left₀ hv.le hv' 2
    change (99/100:ℝ)^2≤‖z‖^2 at hSq
    rw [hEq] at hSq
    nlinarith only [hSq,hV,hu]
  have hRe : u≤‖z‖ := by
    simpa only [z,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
        using Complex.re_le_norm z
  have hUp : u≤(101/100:ℝ) := hRe.trans hN.2
  refine ⟨⟨hLow,hUp⟩,?_⟩
  apply (Real.le_sqrt (by norm_num : (0:ℝ)≤9/10)
    (by positivity : 0≤(u-1/16+v/2)^2+(1/8:ℝ)^2)).2
  have hS : (9/10:ℝ)≤u-1/16+v/2 := by linarith only [hLow,hv]
  have hSq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) hS 2
  nlinarith only [hSq]

end
end AggarwalHuang
