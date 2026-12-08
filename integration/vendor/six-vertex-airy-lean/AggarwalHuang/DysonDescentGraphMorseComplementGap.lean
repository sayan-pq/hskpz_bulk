import AggarwalHuang.DysonDescentGraphMorseLocalization
import AggarwalHuang.DysonMorseInverseBounds

/-! # A quantitative pole gap outside the genuine local descent height image -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem DysonDescentGraphPhaseData.four_radius_le_pole_distance_outside_morse_height_image
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    {d z : ℂ} {K r : ℝ} (hK : 0 < K)
    (hDirection : dysonSaddleHessian x u v*d^2=(-K:ℂ)) (hd : ‖d‖=1)
    (hr : 0 < r) (hSmall : 64*r ≤ v/400) (hz : z ∈ G.source)
    (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 5*r)
    (y : ℝ)
    (hy : y ∉ (fun p : ℝ => (dysonMorseRay G d p).im) '' Ioo (-(16*r)) (16*r)) :
    4*r ≤ ‖D.graph.path y-z‖ := by
  let C := dysonSaddleMorseCoordinate x t u v
  let s := stieltjesSpectralPoint u v
  let w := D.graph.path y
  have hs : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
  have hZero : C s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hzBall : z ∈ Metric.ball s (v/400) := hSrc ▸ hz
  have hZ := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hzBall).2
  change ‖z-s‖ ≤ 2*‖C z-C s‖ at hZ
  rw [hZero,sub_zero] at hZ
  have hZDist : ‖z-s‖ ≤ 10*r := hZ.trans (by
    change 2*‖C z‖ ≤ 10*r
    linarith only [hCoord])
  by_contra hBad
  have hClose : ‖w-z‖ < 4*r := lt_of_not_ge hBad
  have hTriangle := norm_sub_le_norm_sub_add_norm_sub w z s
  have hWDist : ‖w-s‖ < 14*r := by linarith only [hTriangle,hZDist,hClose]
  have hWRadius : ‖w-s‖ < v/400 := by linarith only [hWDist,hSmall,hr]
  have hwBall : w ∈ Metric.ball s (v/400) := by rw [Metric.mem_ball,dist_eq_norm];exact hWRadius
  have hIm := (Complex.abs_im_le_norm (w-s)).trans_lt hWRadius
  have hUpper : 0 < w.im := by
    have hIm' : |w.im-v| < v/400 := by simpa only [s,Complex.sub_im,stieltjesSpectralPoint_im] using hIm
    have hLo := (abs_lt.mp hIm').1
    linarith only [hLo,hv]
  have hW := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hwBall).1
  change ‖C w-C s‖ ≤ (9/8:ℝ)*‖w-s‖ at hW
  rw [hZero,sub_zero] at hW
  have hWCoord : ‖C w‖ < 16*r := by linarith only [hW,hWDist,hr]
  exact hy (D.height_mem_morseRay_image_of_source hG hSrc hK hDirection hd
    (by rw [hSrc];exact hwBall) hUpper hWCoord rfl)

theorem DysonDescentGraphPhaseData.radius_mul_inverse_pole_le_quarter_outside_morse_height_image
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    {d z : ℂ} {K r : ℝ} (hK : 0 < K)
    (hDirection : dysonSaddleHessian x u v*d^2=(-K:ℂ)) (hd : ‖d‖=1)
    (hr : 0 < r) (hSmall : 64*r ≤ v/400) (hz : z ∈ G.source)
    (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 5*r)
    (y : ℝ)
    (hy : y ∉ (fun p : ℝ => (dysonMorseRay G d p).im) '' Ioo (-(16*r)) (16*r)) :
    r*‖(D.graph.path y-z)⁻¹‖ ≤ (1/4:ℝ) := by
  have hGap := D.four_radius_le_pole_distance_outside_morse_height_image hG hSrc hK hDirection hd hr hSmall hz hCoord y hy
  have hPos : 0 < ‖D.graph.path y-z‖ := (by positivity : 0 < 4*r).trans_le hGap
  rw [norm_inv,←div_eq_mul_inv]
  apply (div_le_iff₀ hPos).mpr
  linarith only [hGap]

end
end AggarwalHuang
