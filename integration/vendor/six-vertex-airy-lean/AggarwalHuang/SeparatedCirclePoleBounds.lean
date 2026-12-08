import AggarwalHuang.CircleVerticalPoleIntegral
import AggarwalHuang.CriticalGaussianMass

/-!
# Pointwise bounds for separated vertical and circular Gaussian poles
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def circleVerticalGaussianPole (N v c r α : ℝ) (p : ℝ×ℝ) : ℝ :=
  N*r*Real.exp (-(N*v^2/64)*(|p.2|-v)^2)*
    Real.exp (-(N/2)*(r*Real.cos p.1-r*Real.cos α)^2)*
    ‖(verticalLinePoint c p.2-circleMap 0 r p.1)⁻¹‖

theorem circleVerticalGaussianPole_nonneg {N r : ℝ} (hN : 0≤N) (hr : 0≤r)
    (v c α : ℝ) (p : ℝ×ℝ) : 0≤circleVerticalGaussianPole N v c r α p := by
  unfold circleVerticalGaussianPole
  positivity

theorem measurable_circleVerticalGaussianPole (N v c r α : ℝ) :
    Measurable (circleVerticalGaussianPole N v c r α) := by
  unfold circleVerticalGaussianPole verticalLinePoint
  fun_prop

theorem vertical_circle_inv_pole_le_of_re_separation {c r α θ a g : ℝ}
    (hg : 0<g) (hGap : g≤|c-r*Real.cos α|)
    (hNear : |r*Real.cos θ-r*Real.cos α|≤g/2) :
    ‖(verticalLinePoint c a-circleMap 0 r θ)⁻¹‖≤2/g := by
  have hTriangle := abs_sub_le c (r*Real.cos θ) (r*Real.cos α)
  have hRe := Complex.abs_re_le_norm (verticalLinePoint c a-circleMap 0 r θ)
  rw [Complex.sub_re,verticalLinePoint_re,re_circleMap_zero] at hRe
  have hSep : g/2≤‖verticalLinePoint c a-circleMap 0 r θ‖ := by
    linarith only [hTriangle,hGap,hNear,hRe]
  rw [norm_inv]
  exact (inv_anti₀ (half_pos hg) hSep).trans_eq (by field_simp)

theorem vertical_circle_inv_pole_le_two_of_tail {c r θ a : ℝ}
    (hr : 0≤r) (hrHi : r≤(3/2:ℝ)) (ha : 2≤|a|) :
    ‖(verticalLinePoint c a-circleMap 0 r θ)⁻¹‖≤2 := by
  let z := circleMap (0:ℂ) r θ
  have hz : |z.im|≤3/2 := (Complex.abs_im_le_norm z).trans
    (by simpa only [z,norm_circleMap_zero,abs_of_nonneg hr] using hrHi)
  have hTriangle := abs_sub_le a z.im 0
  simp only [sub_zero] at hTriangle
  have hIm := Complex.abs_im_le_norm (verticalLinePoint c a-z)
  rw [Complex.sub_im,verticalLinePoint_im] at hIm
  have hSep : (1/2:ℝ)≤‖verticalLinePoint c a-z‖ := by linarith only [hz,hTriangle,hIm,ha]
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num : (0:ℝ)<1/2) hSep).trans_eq (by norm_num)

theorem circleVerticalGaussianPole_near_le {N v c r α θ a g : ℝ}
    (hN : 0≤N) (hr : 0≤r) (hrHi : r≤2) (hg : 0<g)
    (hGap : g≤|c-r*Real.cos α|) (hNear : |r*Real.cos θ-r*Real.cos α|≤g/2) :
    circleVerticalGaussianPole N v c r α (θ,a)≤
      (4*N/g)*Real.exp (-(N*v^2/64)*(|a|-v)^2)*
        Real.exp (-(N/2)*(r*Real.cos θ-r*Real.cos α)^2) := by
  have hPole := vertical_circle_inv_pole_le_of_re_separation (a:=a) hg hGap hNear
  unfold circleVerticalGaussianPole
  calc
    _ ≤ N*2*Real.exp (-(N*v^2/64)*(|a|-v)^2)*
        Real.exp (-(N/2)*(r*Real.cos θ-r*Real.cos α)^2)*(2/g) := by
      gcongr
    _ = _ := by ring

theorem circleVerticalGaussianPole_far_le {N v c r α θ a g : ℝ}
    (hN : 0≤N) (hr : 0≤r) (hrHi : r≤2) (hg : 0<g)
    (hFar : g/2≤|r*Real.cos θ-r*Real.cos α|) :
    circleVerticalGaussianPole N v c r α (θ,a)≤
      (2*N*Real.exp (-(N*g^2/8)))*‖(verticalLinePoint c a-circleMap 0 r θ)⁻¹‖ := by
  have hW : Real.exp (-(N*v^2/64)*(|a|-v)^2)≤1 := Real.exp_le_one_iff.mpr (by
    have h := mul_nonneg (show 0≤N*v^2/64 by positivity) (sq_nonneg (|a|-v))
    nlinarith only [h])
  have hSq := pow_le_pow_left₀ (half_pos hg).le hFar 2
  rw [sq_abs] at hSq
  have hZ : Real.exp (-(N/2)*(r*Real.cos θ-r*Real.cos α)^2)≤Real.exp (-(N*g^2/8)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hSq hN]
  unfold circleVerticalGaussianPole
  calc
    _ ≤ N*2*1*Real.exp (-(N*g^2/8))*‖(verticalLinePoint c a-circleMap 0 r θ)⁻¹‖ := by gcongr
    _ = _ := by ring

theorem circleVerticalGaussianPole_far_tail_le {N v c r α θ a g : ℝ}
    (hN : 0≤N) (hr : 0≤r) (hrHi : r≤(3/2:ℝ)) (hg : 0<g)
    (hFar : g/2≤|r*Real.cos θ-r*Real.cos α|) (ha : 2≤|a|) :
    circleVerticalGaussianPole N v c r α (θ,a)≤
      (4*N*Real.exp (-(N*g^2/8)))*Real.exp (-(N*v^2/64)*(|a|-v)^2) := by
  have hPole := vertical_circle_inv_pole_le_two_of_tail (c:=c) (θ:=θ) hr hrHi ha
  have hSq := pow_le_pow_left₀ (half_pos hg).le hFar 2
  rw [sq_abs] at hSq
  have hZ : Real.exp (-(N/2)*(r*Real.cos θ-r*Real.cos α)^2)≤Real.exp (-(N*g^2/8)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hSq hN]
  unfold circleVerticalGaussianPole
  calc
    _ ≤ N*2*Real.exp (-(N*v^2/64)*(|a|-v)^2)*Real.exp (-(N*g^2/8))*2 := by
      gcongr
      linarith only [hrHi]
    _ = _ := by ring

end
end AggarwalHuang
