import AggarwalHuang.SmallSupportDysonTwoSaddles
import AggarwalHuang.DysonPairSaddleSlope

/-!
# Separation of the opposite conjugate local saddle sectors
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

theorem smallSupport_dysonSaddle_real_sub_abs_le_height_sub_abs
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂) :
    4*|u₂-u₁|≤|v₁-v₂| := by
  by_cases hu : u₁≤u₂
  · have h := smallSupport_dysonHeight_drop_of_equal_mass hx hu₁ hu₂ hu hv₁ hv₂ hv₁' hv₂' hMass
    have hv : v₂≤v₁ := by linarith only [h,hu]
    rwa [abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg (sub_nonneg.mpr hv)]
  · have hu' : u₂≤u₁ := (lt_of_not_ge hu).le
    have h := smallSupport_dysonHeight_drop_of_equal_mass hx hu₂ hu₁ hu' hv₂ hv₁ hv₂' hv₁' hMass.symm
    have hv : v₁≤v₂ := by linarith only [h,hu']
    rw [abs_sub_comm u₂ u₁,abs_sub_comm v₁ v₂,
      abs_of_nonneg (sub_nonneg.mpr hu'),abs_of_nonneg (sub_nonneg.mpr hv)]
    exact h

/-- The two opposite conjugate sectors stay apart even when their
underlying saddles have different real coordinates and heights. -/
theorem pairRay_twoSaddles_conjugate_distance_lower_bound
    {u₁ v₁ u₂ v₂ : ℝ} (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hReal : |u₂-u₁|≤(v₁+v₂)/4) (q r : ℝ) :
    (v₁+v₂)/6≤‖dysonPairSaddleRay 1 u₁ v₁ q-conj (dysonPairSaddleRay (-1) u₂ v₂ r)‖ := by
  let z := dysonPairSaddleRay 1 u₁ v₁ q-conj (dysonPairSaddleRay (-1) u₂ v₂ r)
  have hRe : z.re=u₁-u₂+(q+r)/2 := by
    simp only [z,dysonPairSaddleRay,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,
      one_mul,neg_one_mul,Complex.conj_re]
    ring
  have hIm : z.im=v₁+v₂+q+r := by
    simp only [z,dysonPairSaddleRay,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add,
      one_mul,neg_one_mul,Complex.conj_im]
    ring
  have hEq : z.im/2-z.re=(v₁+v₂)/2+(u₂-u₁) := by rw [hRe,hIm]; ring
  have hLo : (v₁+v₂)/4≤z.im/2-z.re := by
    rw [hEq]
    linarith only [(abs_le.mp hReal).1]
  have hNorm : |z.im/2-z.re|≤‖z‖/2+‖z‖ := by
    refine (abs_sub _ _).trans (add_le_add ?_ (Complex.abs_re_le_norm z))
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm z) (by norm_num)
  change (v₁+v₂)/6≤‖z‖
  have h := (le_abs_self _).trans hNorm
  linarith only [hLo,h]

theorem smallSupport_pairRay_twoSaddles_conjugate_distance_lower_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂) (q r : ℝ) :
    (v₁+v₂)/6≤‖dysonPairSaddleRay 1 u₁ v₁ q-conj (dysonPairSaddleRay (-1) u₂ v₂ r)‖ := by
  apply pairRay_twoSaddles_conjugate_distance_lower_bound hv₁ hv₂ _ q r
  have h := smallSupport_dysonSaddle_real_sub_abs_le_height_sub_abs hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂' hMass
  have hAbs : |v₁-v₂|≤v₁+v₂ := by
    rw [abs_sub_le_iff]
    constructor <;> linarith only [hv₁,hv₂]
  linarith only [h,hAbs]

end
end AggarwalHuang
