import AggarwalHuang.SmallSupportDysonAscentGeometry
import AggarwalHuang.SmallSupportDysonConjugateSaddleSeparation

/-!
# Uniform nonlocal separation for contours based at two saddles
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem dysonPairDescent_circle_separation_of_real_ge_half {u v a s : ℝ}
    (hu : (1/2:ℝ)≤u) (hv : v≤(1/16:ℝ)) (ha : |a|≤(1/8:ℝ))
    (hS : s=u-1/16+v/2) (hs : 0<s) (z : ℂ) (hRe : z.re≤s)
    (hCircle : z.re^2+z.im^2=s^2+(1/8:ℝ)^2) :
    (1/32:ℝ)≤‖(dysonPairDescentGraph u v).path a-z‖ := by
  let w := (dysonPairDescentGraph u v).path a
  have hWR : w.re=u+(|a|-v)/2 := by
    simp only [w,dysonPairDescentGraph,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,
      dysonPairDescentReal_eq_tilted ha]
  have hWI : w.im=a := (dysonPairDescentGraph u v).im_path a
  by_cases hZ : z.re≤0
  · have hNorm := Complex.abs_re_le_norm (w-z)
    rw [Complex.sub_re] at hNorm
    have h := (le_abs_self (w.re-z.re)).trans hNorm
    rw [hWR] at h
    linarith only [h,hu,hv,hZ,abs_nonneg a]
  have hZpos : 0≤z.re := (lt_of_not_ge hZ).le
  have hAbsIm : (1/8:ℝ)≤|z.im| := by
    have hSq := pow_le_pow_left₀ hZpos hRe 2
    nlinarith only [hCircle,hSq,sq_abs z.im,abs_nonneg z.im]
  by_cases hA : |a|≤(3/32:ℝ)
  · have hTri := abs_add_le (z.im-a) a
    rw [sub_add_cancel] at hTri
    have h := Complex.abs_im_le_norm (w-z)
    rw [Complex.sub_im,hWI,abs_sub_comm] at h
    linarith only [hAbsIm,hA,hTri,h]
  · have hA' : (3/32:ℝ)≤|a| := (lt_of_not_ge hA).le
    have hNorm := Complex.abs_re_le_norm (w-z)
    rw [Complex.sub_re] at hNorm
    have h := (le_abs_self (w.re-z.re)).trans hNorm
    rw [hWR] at h
    rw [hS] at hRe
    linarith only [h,hA',hRe,hv]

theorem dysonTwoSaddle_effective_height_bounds {u₁ v₁ u₂ v₂ : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤(1/16:ℝ)) (hv₂' : v₂≤(1/16:ℝ))
    (hReal : |u₂-u₁|≤|v₁-v₂|/4) :
    0<(v₁+v₂)/2+(u₂-u₁) ∧ (v₁+v₂)/2+(u₂-u₁)≤(1/16:ℝ) := by
  by_cases h12 : v₁≤v₂
  · rw [abs_of_nonpos (sub_nonpos.mpr h12)] at hReal
    constructor <;> linarith only [(abs_le.mp hReal).1,(abs_le.mp hReal).2,hv₁,hv₂,hv₁',hv₂']
  · rw [abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge h12).le)] at hReal
    constructor <;> linarith only [(abs_le.mp hReal).1,(abs_le.mp hReal).2,hv₁,hv₂,hv₁',hv₂']

theorem dysonTwoSaddle_far_separation {u₁ v₁ u₂ v₂ a : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤(1/16:ℝ)) (hv₂' : v₂≤(1/16:ℝ))
    (hReal : |u₂-u₁|≤|v₁-v₂|/4) (ha : (1/8:ℝ)≤|a|)
    (z : ℂ) (hz : dysonPairAscentPoint u₂ v₂ z) :
    (1/32:ℝ)≤‖(dysonPairDescentGraph u₁ v₁).path a-z‖ := by
  let U := (u₁+u₂)/2+(v₂-v₁)/4
  let V := (v₁+v₂)/2+(u₂-u₁)
  have hV := dysonTwoSaddle_effective_height_bounds hv₁ hv₂ hv₁' hv₂' hReal
  have hEnd : U+V/2=u₂+v₂/2 := by dsimp only [U,V]; ring
  have hStart : U-1/16+V/2=u₂-1/16+v₂/2 := by dsimp only [U,V]; ring
  have hGeo : dysonPairAscentPoint U V z := by
    unfold dysonPairAscentPoint
    rw [hEnd,hStart]
    exact hz
  have hPath : (dysonPairDescentGraph U V).path a=(dysonPairDescentGraph u₁ v₁).path a := by
    change (dysonPairDescentReal U V a:ℂ)+(a:ℂ)*I=(dysonPairDescentReal u₁ v₁ a:ℂ)+(a:ℂ)*I
    congr 2
    unfold dysonPairDescentReal
    dsimp only [U,V]
    ring
  have h := dysonPairAscentPoint_far_descent_separation hV.2 ha z hGeo
  rwa [hPath] at h

theorem dysonTwoSaddle_circle_separation {u₁ v₁ u₂ v₂ a : ℝ}
    (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤(1/16:ℝ)) (hv₂' : v₂≤(1/16:ℝ))
    (hReal : |u₂-u₁|≤|v₁-v₂|/4) (ha : |a|≤(1/8:ℝ))
    (z : ℂ) (hRe : z.re≤u₂-1/16+v₂/2)
    (hCircle : z.re^2+z.im^2=(u₂-1/16+v₂/2)^2+(1/8:ℝ)^2) :
    (1/32:ℝ)≤‖(dysonPairDescentGraph u₁ v₁).path a-z‖ := by
  let U := (u₁+u₂)/2+(v₂-v₁)/4
  let V := (v₁+v₂)/2+(u₂-u₁)
  have hV := dysonTwoSaddle_effective_height_bounds hv₁ hv₂ hv₁' hv₂' hReal
  have hU : (1/2:ℝ)≤U := by dsimp only [U]; linarith only [hu₁,hu₂,hv₁',hv₂]
  have hStart : u₂-1/16+v₂/2=U-1/16+V/2 := by dsimp only [U,V]; ring
  have hPath : (dysonPairDescentGraph U V).path a=(dysonPairDescentGraph u₁ v₁).path a := by
    change (dysonPairDescentReal U V a:ℂ)+(a:ℂ)*I=(dysonPairDescentReal u₁ v₁ a:ℂ)+(a:ℂ)*I
    congr 2
    unfold dysonPairDescentReal
    dsimp only [U,V]
    ring
  have h := dysonPairDescent_circle_separation_of_real_ge_half hU hV.2 ha hStart
    (by linarith only [hu₂,hv₂] : 0<u₂-1/16+v₂/2) z hRe hCircle
  rwa [hPath] at h

end
end AggarwalHuang
