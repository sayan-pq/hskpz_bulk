import AggarwalHuang.DysonTiltedResidue

/-!
# The bounded piecewise-linear descent graph and its crossings
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

def dysonPairDescentReal (u v a : ℝ) : ℝ :=
  u+(min |a| (1/8)-v)/2

theorem continuous_dysonPairDescentReal (u v : ℝ) : Continuous (dysonPairDescentReal u v) := by
  unfold dysonPairDescentReal
  fun_prop

theorem dysonPairDescentReal_bounds (u v a : ℝ) :
    u-v/2≤dysonPairDescentReal u v a ∧
      dysonPairDescentReal u v a≤u+1/16-v/2 := by
  have hLo : 0≤min |a| (1/8:ℝ) := le_min (abs_nonneg _) (by norm_num)
  have hHi : min |a| (1/8:ℝ)≤1/8 := min_le_right _ _
  unfold dysonPairDescentReal
  constructor <;> linarith only [hLo,hHi]

theorem dysonPairDescentReal_even (u v a : ℝ) :
    dysonPairDescentReal u v (-a)=dysonPairDescentReal u v a := by
  simp only [dysonPairDescentReal,abs_neg]

theorem dysonPairDescentReal_eq_constant {u v a : ℝ} (ha : (1/8:ℝ)≤|a|) :
    dysonPairDescentReal u v a=u+1/16-v/2 := by
  rw [dysonPairDescentReal,min_eq_right ha]
  ring

theorem dysonPairDescentReal_eq_tilted {u v a : ℝ} (ha : |a|≤(1/8:ℝ)) :
    dysonPairDescentReal u v a=u+(|a|-v)/2 := by
  rw [dysonPairDescentReal,min_eq_left ha]

/-- On each of the two right-hand ascent pieces, the descent graph
crosses only at the corresponding saddle. -/
theorem dysonPairDescentReal_rightArc_cut {u v q : ℝ} {sgn : ℝ}
    (hv : 0≤v) (hσ : sgn^2=1)
    (hq : q∈Icc (u-1/16+v/2) (u+v/2)) :
    let z := (q:ℂ)+((sgn*2*(u+v/2-q):ℝ):ℂ)*I
    (dysonPairDescentReal u v z.im<z.re ↔ u<q) ∧
      (dysonPairDescentReal u v z.im=z.re ↔ q=u) := by
  intro z
  have hAbsσ : |sgn|=1 := by rw [← Real.sqrt_sq_eq_abs,hσ,Real.sqrt_one]
  have hIm : |z.im|=2*(u+v/2-q) := by
    simp only [z,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add]
    rw [abs_mul,abs_mul,hAbsσ,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (sub_nonneg.mpr hq.2)]
  have hRe : z.re=q := by
    simp only [z,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
  have hHi : |z.im|≤(1/8:ℝ) := by rw [hIm]; linarith only [hq.1]
  have hH : dysonPairDescentReal u v z.im=2*u-q := by
    rw [dysonPairDescentReal_eq_tilted hHi,hIm]
    ring
  rw [hH,hRe]
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- The left circular completion stays outside the region whose pole
is crossed by the descent graph. -/
theorem dysonPairDescentReal_leftArc_no_cut {u v : ℝ} (hv : v≤(1/16:ℝ)) (z : ℂ)
    (hz : z.re≤u-1/16+v/2) :
    z.re≤dysonPairDescentReal u v z.im := by
  have h := (dysonPairDescentReal_bounds u v z.im).1
  linarith only [hz,h,hv]

theorem dysonPairDescentReal_leftArc_ne {u v : ℝ} (hv : v<(1/16:ℝ)) (z : ℂ)
    (hz : z.re≤u-1/16+v/2) :
    z.re<dysonPairDescentReal u v z.im := by
  have h := (dysonPairDescentReal_bounds u v z.im).1
  linarith only [hz,h,hv]

end
end AggarwalHuang
