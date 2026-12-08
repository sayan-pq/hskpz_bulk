import AggarwalHuang.DysonLocalVerticalCountBound
import AggarwalHuang.DysonDescentGraphMorseSegmentGeometry
import AggarwalHuang.DysonDescentGraphMorseComplementGap
import AggarwalHuang.DysonMorseSmallPhaseScale

/-! # A source-derived local count bound at the polynomial Morse cutoff -/

namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonDescentGraphPhaseData.radius_mul_norm_vertical_count_le_of_separated
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v r P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d z : ℂ} {K : ℝ} (hK : 0 < K)
    (hDirection : dysonSaddleHessian x u v*d^2=(-K:ℂ)) (hd : ‖d‖=1)
    (hr : 0 < r) (hP : 1000000 ≤ P)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹)
    (hz : z ∈ G.source) (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 5*r)
    (hOff : (D.graph.path z.im).re ≠ z.re) (hc : z.re < c) :
    r*‖dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z‖ ≤ 40000 := by
  let H := dysonSaddleHessian x u v
  let κ := ‖H‖
  have hP0 : 0 < P := by linarith only [hP]
  have hNorm : ‖H*d^2/2‖=κ/2 := by
    simp only [norm_div,norm_mul,norm_pow,hd,one_pow,mul_one,Complex.norm_ofNat,κ]
  have hScale4 : ‖H*d^2/2‖*(4*r)^2=((P/4)^2)⁻¹ := by
    rw [hNorm]
    calc
      _ = 16*(κ*r^2/2) := by ring
      _ = 16*(P^2)⁻¹ := by rw [show κ*r^2/2=(P^2)⁻¹ from hScale]
      _ = _ := by field_simp;norm_num
  have hRadius := morse_scaled_radius_le_height_div_25600
    (show 100000 ≤ P/4 by linarith only [hP]) hv
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand.le)
    (show (6/7:ℝ) ≤ ‖d‖ by rw [hd];norm_num) hScale4
  have hSmall : 16*r ≤ v/6400 := by linarith only [hRadius]
  have hP2 : (32000:ℝ) ≤ P^2 := by nlinarith only [hP,sq_nonneg (P-1000000)]
  have hInv := inv_anti₀ (by norm_num : (0:ℝ)<32000) hP2
  have hBudget : ‖H‖*(40*r)^2 ≤ 1/10 := by
    change κ*r^2/2=(P^2)⁻¹ at hScale
    change ‖H‖*(40*r)^2 ≤ 1/10
    change (P^2)⁻¹ ≤ (32000:ℝ)⁻¹ at hInv
    norm_num at hInv
    change κ*(40*r)^2 ≤ 1/10
    nlinarith only [hScale,hInv]
  obtain ⟨lo,hi,hLH,-,hOpen,hLocal,hLoL,hLoU,hHiL,hHiU,hLength⟩ :=
    D.exists_morse_height_interval_geometry k hBand hG hSrc hTarget hK hDirection hd hr hSmall hz hCoord
  have hZ : ‖z-stieltjesSpectralPoint u v‖ ≤ 40*r := by
    have hs : stieltjesSpectralPoint u v ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) :=
      Metric.mem_ball_self (by positivity)
    have hInvZ := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs (hSrc ▸ hz)).2
    have hZero : dysonSaddleMorseCoordinate x t u v (stieltjesSpectralPoint u v)=0 :=
      (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
    rw [hZero,sub_zero] at hInvZ
    linarith only [hInvZ,hCoord,hr]
  have hLength' : (∫ y in lo..hi,‖D.graph.velocity y‖) ≤ 100*r := by
    rw [intervalIntegral.integral_of_le hLH.le,←integral_Icc_eq_integral_Ioc]
    exact hLength
  have hGap (y : ℝ) (hy : y ∉ Icc lo hi) : 4*r ≤ ‖D.graph.path y-z‖ := by
    apply D.four_radius_le_pole_distance_outside_morse_height_image hG hSrc hK hDirection hd hr
      (by linarith only [hSmall,hr]) hz hCoord y
    rw [hOpen]
    exact fun h => hy (Ioo_subset_Icc_self h)
  exact D.radius_mul_norm_vertical_count_le_of_local_interval hr (by linarith only [hSmall,hr]) hBudget
    hLH.le hLength' hLocal hZ hOff hc hLoL hLoU hHiL hHiU hGap

end
end AggarwalHuang
