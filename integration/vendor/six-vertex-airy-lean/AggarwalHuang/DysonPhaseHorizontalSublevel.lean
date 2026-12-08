import AggarwalHuang.DysonPhaseInfinity

/-!
# Real phase sublevels in positive horizontal strips

A positive lower height bounds every source logarithm below. The real
quadratic term then bounds the real coordinate on a real phase sublevel.
Thus a descending phase curve that escapes in norm and stays above the
real axis also escapes in imaginary height.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem re_finiteDysonPhase_eq_quadratic_add_log_norm {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (w : ℂ) :
    (finiteDysonPhase t E x w).re=
      ((w.re-E)^2-w.im^2)/(2*t)+∑ i,Real.log ‖w-(x i:ℂ)‖ := by
  unfold finiteDysonPhase
  have hReSum : (∑ i,Complex.log (w-(x i:ℂ))).re=∑ i,Real.log ‖w-(x i:ℂ)‖ := by
    change Complex.reCLM (∑ i,Complex.log (w-(x i:ℂ)))=_
    rw [map_sum]
    simp only [Complex.reCLM_apply,Complex.log_re]
  rw [Complex.add_re,Complex.div_ofReal_re,hReSum]
  simp only [pow_two,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]

theorem isBounded_finiteDysonPhase_sublevel_horizontal_strip {n : ℕ}
    (x : Fin n → ℝ) {t h : ℝ} (ht : 0 < t) (hh : 0 < h)
    (E a B : ℝ) :
    Bornology.IsBounded {w : ℂ | h ≤ w.im ∧ w.im ≤ B ∧
      (finiteDysonPhase t E x w).re ≤ a} := by
  let N := (n:ℝ)
  let C := 2*t*(|a|+N*|Real.log h|)+B^2
  have hN : 0 ≤ N := Nat.cast_nonneg n
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := |E|+C+1+B)).subset
  intro w hw
  have hHeight : 0 ≤ w.im := hh.le.trans hw.1
  have hLogs : N*Real.log h ≤ ∑ i,Real.log ‖w-(x i:ℂ)‖ := by
    calc
      _ = ∑ _i : Fin n,Real.log h := by simp [N,nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply Real.log_le_log hh
        apply hw.1.trans
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_of_nonneg hHeight]
          using Complex.abs_im_le_norm (w-(x i:ℂ))
  have hRe := re_finiteDysonPhase_eq_quadratic_add_log_norm x t E w
  have hQuad : (w.re-E)^2 ≤ C := by
    have hAlgebra := (div_le_iff₀ (by positivity : 0 < 2*t)).mp
      (show ((w.re-E)^2-w.im^2)/(2*t) ≤ a-N*Real.log h by linarith only [hw.2.2,hLogs,hRe])
    have hSq : w.im^2 ≤ B^2 := pow_le_pow_left₀ hHeight hw.2.1 2
    have hLogAbs := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log h)) hN
    have hAAbs := le_abs_self a
    dsimp only [C]
    nlinarith only [hAlgebra,hSq,mul_le_mul_of_nonneg_left
      (add_le_add hAAbs hLogAbs) (by positivity : 0 ≤ 2*t)]
  have hReal : |w.re-E| ≤ C+1 := by
    have h := sq_nonneg (|w.re-E|-1)
    nlinarith only [hQuad,h,hC,sq_abs (w.re-E)]
  have hReAbs : |w.re| ≤ |E|+C+1 := by
    have h := abs_add_le (w.re-E) E
    rw [sub_add_cancel] at h
    linarith only [h,hReal]
  have hNorm := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hHeight] at hNorm
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith only [hNorm,hReAbs,hw.2.1]

theorem tendsto_im_atTop_of_norm_atTop_and_phase_re_upper
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t h : ℝ}
    (ht : 0 < t) (hh : 0 < h) (E a : ℝ) (W : α → ℂ)
    (hNorm : Tendsto (fun q => ‖W q‖) l atTop)
    (hHeight : ∀ᶠ q in l,h ≤ (W q).im)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).re ≤ a) :
    Tendsto (fun q => (W q).im) l atTop := by
  apply tendsto_atTop.mpr
  intro B
  by_cases hB : B ≤ h
  · exact hHeight.mono fun q hq => hB.trans hq
  · obtain ⟨R,hR⟩ := (isBounded_finiteDysonPhase_sublevel_horizontal_strip x ht hh E a B).exists_norm_le
    filter_upwards [hHeight,hPhase,hNorm.eventually_gt_atTop R] with q hq hP hLarge
    by_contra hNot
    have hMem : W q ∈ {w : ℂ | h ≤ w.im ∧ w.im ≤ B ∧
        (finiteDysonPhase t E x w).re ≤ a} := ⟨hq,(le_of_not_ge hNot),hP⟩
    exact (not_le_of_gt hLarge) (hR (W q) hMem)

end
end AggarwalHuang
