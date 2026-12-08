import AggarwalHuang.CurveExponentialDoublePole
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-! # A bounded derivative removes reflected corners at real infinity -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section

def rightRealStrip (R B : ℝ) : Set ℂ := {w | R ≤ w.re ∧ |w.im| ≤ B}

theorem convex_rightRealStrip (R B : ℝ) : Convex ℝ (rightRealStrip R B) := by
  simp only [rightRealStrip,abs_le]
  exact (convex_halfSpace_re_ge R).inter
    ((convex_halfSpace_im_ge (-B)).inter (convex_halfSpace_im_le B))

theorem norm_primitive_reflection_difference_le
    {f f' : ℂ → ℂ} {R M B : ℝ}
    (hD : ∀ w ∈ rightRealStrip R B, HasDerivAt f (f' w) w)
    (hBound : ∀ w ∈ rightRealStrip R B, ‖f' w‖ ≤ M)
    {w z : ℂ} (hRe : R ≤ w.re-z.re) (hIm : |w.im|+|z.im| ≤ B) :
    ‖f (w-z)-f (w-conj z)‖ ≤ 2*M*|z.im| := by
  have hLeft : w-z ∈ rightRealStrip R B := by
    refine ⟨hRe,?_⟩
    have hAbs : |w.im-z.im| ≤ |w.im|+|z.im| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le w.im (-z.im)
    exact hAbs.trans hIm
  have hRight : w-conj z ∈ rightRealStrip R B := by
    refine ⟨by simpa only [Complex.sub_re,Complex.conj_re] using hRe,?_⟩
    simpa only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add] using
      (abs_add_le w.im z.im).trans hIm
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p hp => (hD p hp).hasDerivWithinAt) hBound
    (convex_rightRealStrip R B) hRight hLeft
  have hN : ‖(w-z)-(w-conj z)‖ = 2*|z.im| := by
    rw [show (w-z)-(w-conj z) = ((-2*z.im:ℝ):ℂ)*I by
      apply Complex.ext
      · simp
      · simp; ring]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    norm_num
  rw [hN] at h
  linarith

theorem tendsto_primitive_reflection_difference_zero_of_strip_derivative_bound
    {α : Type*} {F : Filter α} (W Z : α → ℂ) {f f' : ℂ → ℂ} {R M B : ℝ}
    (hD : ∀ w ∈ rightRealStrip R B, HasDerivAt f (f' w) w)
    (hBound : ∀ w ∈ rightRealStrip R B, ‖f' w‖ ≤ M)
    (hB : 0 < B)
    (hWHeight : Tendsto (fun q => (W q).im) F (𝓝 0))
    (hZHeight : Tendsto (fun q => (Z q).im) F (𝓝 0))
    (hRe : ∀ᶠ q in F, R ≤ (W q).re-(Z q).re) :
    Tendsto (fun q => f (W q-Z q)-f (W q-conj (Z q))) F (𝓝 0) := by
  have hSmall : ∀ᶠ q in F, |(W q).im|+|(Z q).im| < B :=
    (show Tendsto (fun q => |(W q).im|+|(Z q).im|) F (𝓝 0) by
      simpa only [abs_zero,zero_add] using hWHeight.abs.add hZHeight.abs).eventually
        (Iio_mem_nhds hB)
  apply squeeze_zero_norm' (a := fun q => 2*M*|(Z q).im|)
  · filter_upwards [hRe,hSmall] with q hq hSmall
    exact norm_primitive_reflection_difference_le hD hBound hq hSmall.le
  · simpa only [abs_zero,mul_zero] using hZHeight.abs.const_mul (2*M)

theorem abs_re_primitive_reflection_difference_le_of_conj
    {f f' : ℂ → ℂ} {R M B : ℝ}
    (hD : ∀ w ∈ rightRealStrip R B, HasDerivAt f (f' w) w)
    (hBound : ∀ w ∈ rightRealStrip R B, ‖f' w‖ ≤ M)
    (hConj : ∀ w ∈ rightRealStrip R B, f (conj w) = conj (f w))
    {w z : ℂ} (hRe : R ≤ w.re-z.re) (hIm : |w.im|+|z.im| ≤ B) :
    |(f (w-z)-f (w-conj z)).re| ≤ 2*M*|w.im| := by
  have hPoint : conj w-z ∈ rightRealStrip R B := by
    refine ⟨by simpa only [Complex.sub_re,Complex.conj_re] using hRe,?_⟩
    have hAbs : |(-w.im)-z.im| ≤ |w.im|+|z.im| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (-w.im) (-z.im)
    exact hAbs.trans hIm
  have hReEq : (f (w-conj z)).re = (f (conj w-z)).re := by
    have h := congrArg Complex.re (hConj (conj w-z) hPoint)
    simpa only [map_sub,Complex.conj_conj,Complex.conj_re] using h
  have hNorm : ‖f (w-z)-f (conj w-z)‖ ≤ 2*M*|w.im| := by
    have h := norm_primitive_reflection_difference_le hD hBound (w := -z) (z := -w)
      (by simp only [Complex.neg_re]; linarith)
      (by simpa only [Complex.neg_im,abs_neg,add_comm] using hIm)
    rw [show (-z)-(-w) = w-z by ring,
      show (-z)-conj (-w) = conj w-z by rw [map_neg]; ring] at h
    simpa only [Complex.neg_im,abs_neg] using h
  calc
    _ = |(f (w-z)-f (conj w-z)).re| := by simp only [Complex.sub_re,hReEq]
    _ ≤ ‖f (w-z)-f (conj w-z)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := hNorm

theorem tendsto_re_primitive_reflection_difference_zero_of_strip_derivative_bound
    {α : Type*} {F : Filter α} (W Z : α → ℂ) {f f' : ℂ → ℂ} {R M B : ℝ}
    (hD : ∀ w ∈ rightRealStrip R B, HasDerivAt f (f' w) w)
    (hBound : ∀ w ∈ rightRealStrip R B, ‖f' w‖ ≤ M)
    (hConj : ∀ w ∈ rightRealStrip R B, f (conj w) = conj (f w))
    (hWHeight : Tendsto (fun q => (W q).im) F (𝓝 0))
    (hIm : ∀ᶠ q in F, |(W q).im|+|(Z q).im| ≤ B)
    (hRe : ∀ᶠ q in F, R ≤ (W q).re-(Z q).re) :
    Tendsto (fun q => (f (W q-Z q)-f (W q-conj (Z q))).re) F (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun q => 2*M*|(W q).im|)
  · filter_upwards [hRe,hIm] with q hq hSmall
    simpa only [Real.norm_eq_abs] using
      abs_re_primitive_reflection_difference_le_of_conj hD hBound hConj hq hSmall
  · simpa only [abs_zero,mul_zero] using hWHeight.abs.const_mul (2*M)

end
end AggarwalHuang
