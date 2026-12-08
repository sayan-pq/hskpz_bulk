import AggarwalHuang.DysonFarVerticalStripGaussianBound

/-! # Polynomial phase growth in the actual real coordinate of a thin remote strip -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem norm_finiteDysonPhase_far_vertical_strip_le {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E U A y : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (hFar : A+1 ≤ |U|) (hy : |y| ≤ 1) :
    ‖finiteDysonPhase t E x (verticalLinePoint U y)‖ ≤
      (|U|+1+|E|)^2/(2*t)+(n:ℝ)*(|U|+1+A+Real.pi) := by
  let z := verticalLinePoint U y
  have hNorm : ‖z‖ ≤ |U|+1 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    simp only [z,verticalLinePoint_re,verticalLinePoint_im] at h
    linarith only [h,hy]
  have hNode (i : Fin n) : 1 ≤ ‖z-(x i:ℂ)‖ := by
    have h := abs_add_le (U-x i) (x i)
    rw [sub_add_cancel] at h
    have hGap : 1 ≤ |U-x i| := by linarith only [h,hFar,hSource i]
    exact hGap.trans (by simpa only [z,Complex.sub_re,verticalLinePoint_re,Complex.ofReal_re] using
      Complex.abs_re_le_norm (z-(x i:ℂ)))
  have hLog (i : Fin n) : ‖Complex.log (z-(x i:ℂ))‖ ≤ |U|+1+A+Real.pi := by
    have h := norm_complex_log_le_abs_real_log_norm_add_pi (z-(x i:ℂ))
    rw [abs_of_nonneg (Real.log_nonneg (hNode i))] at h
    have hL := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hNode i))
    have hD : ‖z-(x i:ℂ)‖ ≤ |U|+1+A :=
      (norm_sub_le _ _).trans (by
        simpa only [Complex.norm_real,Real.norm_eq_abs] using add_le_add hNorm (hSource i))
    linarith only [h,hL,hD]
  have hD : ‖z-(E:ℂ)‖ ≤ |U|+1+|E| :=
    (norm_sub_le _ _).trans (by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using add_le_add_left hNorm |E|)
  have hSq := pow_le_pow_left₀ (norm_nonneg (z-(E:ℂ))) hD 2
  have hQ : ‖(z-(E:ℂ))^2/((2*t:ℝ):ℂ)‖ ≤ (|U|+1+|E|)^2/(2*t) := by
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*t)]
    exact div_le_div_of_nonneg_right hSq (by positivity)
  have hSum : ‖∑ i : Fin n,Complex.log (z-(x i:ℂ))‖ ≤
      (n:ℝ)*(|U|+1+A+Real.pi) := by
    have h : ‖∑ i : Fin n,Complex.log (z-(x i:ℂ))‖ ≤
        ∑ _i : Fin n,(|U|+1+A+Real.pi) :=
      (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun i _ => hLog i))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  exact (norm_add_le _ _).trans (add_le_add hQ hSum)

theorem eventually_norm_finiteDysonPhase_sub_le_real_sq
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E A : ℝ) (hSource : ∀ i,|x i| ≤ A) (offset : ℂ) (Z : α → ℂ)
    (hReal : Tendsto (fun q => |(Z q).re|) l atTop)
    (hHeight : Tendsto (fun q => (Z q).im) l (𝓝 0)) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ q in l,
      ‖finiteDysonPhase t E x (Z q)-offset‖ ≤ C*|(Z q).re|^2 := by
  let C := (2+|E|)^2/(2*t)+(n:ℝ)*(2+|A|+Real.pi)+‖offset‖+1
  have hC : 0 < C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  have hAbs : Tendsto (fun q => |(Z q).im|) l (𝓝 0) := by simpa only [abs_zero] using hHeight.abs
  filter_upwards [hReal.eventually_ge_atTop (A+1),hReal.eventually_ge_atTop 1,
    hAbs.eventually_le_const (by norm_num : (0:ℝ)<1)] with q hFar hOne hY
  let X := |(Z q).re|
  have hX0 : 0 ≤ X := abs_nonneg _
  have hX1 : 1 ≤ X := hOne
  have hX2 : 1 ≤ X^2 := one_le_pow₀ hX1
  have hXX : X ≤ X^2 := by nlinarith only [hX1,sq_nonneg (X-1)]
  have hEnd : verticalLinePoint (Z q).re (Z q).im=Z q := Complex.re_add_im (Z q)
  have hPoint := norm_finiteDysonPhase_far_vertical_strip_le x ht E (Z q).re A (Z q).im hSource hFar hY
  rw [hEnd] at hPoint
  have hLinear : X+1+|E| ≤ (2+|E|)*X := by
    have h := mul_le_mul_of_nonneg_left hX1 (by positivity : 0 ≤ 1+|E|)
    nlinarith only [h]
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ X+1+|E|) hLinear 2
  have hQuad : (X+1+|E|)^2/(2*t) ≤ ((2+|E|)^2/(2*t))*X^2 := by
    have h := div_le_div_of_nonneg_right hSq (by positivity : 0 ≤ 2*t)
    exact h.trans_eq (by ring)
  have hConst := mul_le_mul_of_nonneg_left hX2
    (by positivity : 0 ≤ 1+|A|+Real.pi)
  have hLinear2 : X+1+A+Real.pi ≤ (2+|A|+Real.pi)*X^2 := by
    nlinarith only [hConst,hXX,le_abs_self A]
  have hCount := mul_le_mul_of_nonneg_left hLinear2 (Nat.cast_nonneg n : (0:ℝ)≤n)
  have hOffset := mul_le_mul_of_nonneg_left hX2 (norm_nonneg offset)
  have hNorm := norm_sub_le (finiteDysonPhase t E x (Z q)) offset
  change ‖finiteDysonPhase t E x (Z q)-offset‖ ≤ C*X^2
  dsimp only [C]
  change ‖finiteDysonPhase t E x (Z q)‖ ≤ (X+1+|E|)^2/(2*t)+(n:ℝ)*(X+1+A+Real.pi) at hPoint
  nlinarith only [hNorm,hPoint,hQuad,hCount,hOffset,sq_nonneg X]

end
end AggarwalHuang
