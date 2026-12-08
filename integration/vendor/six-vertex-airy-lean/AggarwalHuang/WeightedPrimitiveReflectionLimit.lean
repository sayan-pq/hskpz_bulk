import AggarwalHuang.CurvePrimitiveReflectionLimit

/-! # Reflected primitive cancellation with the actual complex contour velocity -/

namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem abs_re_weighted_primitive_reflection_le
    {f f' : ℂ → ℂ} {R M B : ℝ}
    (hD : ∀ w ∈ rightRealStrip R B, HasDerivAt f (f' w) w)
    (hBound : ∀ w ∈ rightRealStrip R B, ‖f' w‖ ≤ M)
    (hConj : ∀ w ∈ rightRealStrip R B, f (conj w)=conj (f w))
    (a : ℂ) {w z : ℂ} (hRe : R ≤ w.re-z.re) (hIm : |w.im|+|z.im| ≤ B) :
    |(a*f (w-z)-conj a*f (w-conj z)).re| ≤ 2*‖a‖*M*|w.im| := by
  have hPoint : conj w-z ∈ rightRealStrip R B := by
    refine ⟨by simpa only [Complex.sub_re,Complex.conj_re] using hRe,?_⟩
    have hAbs : |(-w.im)-z.im| ≤ |w.im|+|z.im| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (-w.im) (-z.im)
    exact hAbs.trans hIm
  have hFC : f (w-conj z)=conj (f (conj w-z)) := by
    simpa only [map_sub,Complex.conj_conj] using hConj (conj w-z) hPoint
  have hReal : (a*f (w-z)-conj a*f (w-conj z)).re=
      (a*(f (w-z)-f (conj w-z))).re := by
    rw [hFC]
    simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
    ring
  have hNorm : ‖f (w-z)-f (conj w-z)‖ ≤ 2*M*|w.im| := by
    have h := norm_primitive_reflection_difference_le hD hBound (w:=-z) (z:=-w)
      (by simp only [Complex.neg_re];linarith only [hRe])
      (by simpa only [Complex.neg_im,abs_neg,add_comm] using hIm)
    rw [show (-z)-(-w)=w-z by ring,
      show (-z)-conj (-w)=conj w-z by rw [map_neg];ring] at h
    simpa only [Complex.neg_im,abs_neg] using h
  rw [hReal]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hNorm (norm_nonneg a)).trans_eq (by ring)

theorem tendsto_re_weighted_primitive_reflection_zero
    {α : Type*} {F : Filter α} (W Z : α → ℂ) {f f' : ℂ → ℂ} {R M B : ℝ}
    (hD : ∀ w ∈ rightRealStrip R B, HasDerivAt f (f' w) w)
    (hBound : ∀ w ∈ rightRealStrip R B, ‖f' w‖ ≤ M)
    (hConj : ∀ w ∈ rightRealStrip R B, f (conj w)=conj (f w)) (a : ℂ)
    (hHeight : Tendsto (fun q => (W q).im) F (𝓝 0))
    (hIm : ∀ᶠ q in F, |(W q).im|+|(Z q).im| ≤ B)
    (hRe : ∀ᶠ q in F,R ≤ (W q).re-(Z q).re) :
    Tendsto (fun q => (a*f (W q-Z q)-conj a*f (W q-conj (Z q))).re) F (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun q => 2*‖a‖*M*|(W q).im|)
  · filter_upwards [hRe,hIm] with q hq hI
    simpa only [Real.norm_eq_abs] using abs_re_weighted_primitive_reflection_le hD hBound hConj a hq hI
  · simpa only [abs_zero,mul_zero] using hHeight.abs.const_mul (2*‖a‖*M)

end
end AggarwalHuang
