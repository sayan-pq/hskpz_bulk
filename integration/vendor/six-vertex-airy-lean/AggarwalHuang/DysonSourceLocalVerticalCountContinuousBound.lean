import AggarwalHuang.DysonSourceLocalVerticalCountBound

/-! # The source local count bound extends through the actual descent graph -/

namespace AggarwalHuang
open Complex Set MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonDescentGraphPhaseData.radius_mul_norm_vertical_count_le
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
    (hz : z ∈ G.source) (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 4*r)
    (hc : z.re < c) :
    r*‖dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z‖ ≤ 40000 := by
  by_cases hOff : (D.graph.path z.im).re ≠ z.re
  · exact D.radius_mul_norm_vertical_count_le_of_separated k hBand hG hSrc hTarget hK hDirection hd
      hr hP hScale hz (hCoord.trans (by linarith only [hr])) hOff hc
  have hOn : (D.graph.path z.im).re=z.re := not_ne_iff.mp hOff
  let δ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  let Z : ℕ → ℂ := fun n => z+(δ n:ℂ)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hZ : Tendsto Z atTop (𝓝 z) := by
    simpa only [Z,Function.comp_def,Complex.ofReal_zero,add_zero] using tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0 |>.comp hδ)
  have hδPos (n : ℕ) : 0 < δ n := by dsimp only [δ];positivity
  have hZOff (n : ℕ) : (D.graph.path (Z n).im).re ≠ (Z n).re := by
    dsimp only [Z]
    simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,Complex.ofReal_re,hOn]
    exact ne_of_lt (lt_add_of_pos_right _ (hδPos n))
  have hZSource : ∀ᶠ n in atTop,Z n ∈ G.source := hZ.eventually (G.open_source.mem_nhds hz)
  have hZRe : ∀ᶠ n in atTop,(Z n).re < c :=
    (Complex.continuous_re.continuousAt.tendsto.comp hZ).eventually (Iio_mem_nhds hc)
  have hContC : ContinuousAt (dysonSaddleMorseCoordinate x t u v) z := by
    rw [←hG]
    exact (G.continuousOn z hz).continuousAt (G.open_source.mem_nhds hz)
  have hZCoord : ∀ᶠ n in atTop,‖dysonSaddleMorseCoordinate x t u v (Z n)‖ ≤ 5*r := by
    have hStrict : ‖dysonSaddleMorseCoordinate x t u v z‖ < 5*r := by linarith only [hCoord,hr]
    exact ((hContC.norm.tendsto.comp hZ).eventually (Iio_mem_nhds hStrict)).mono (fun _ h => h.le)
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  have hUpper : 0 < z.im := by
    have hDist : ‖z-stieltjesSpectralPoint u v‖ < v/400 := by
      simpa only [hSrc,Metric.mem_ball,dist_eq_norm] using hz
    have h := Complex.abs_im_le_norm (z-stieltjesSpectralPoint u v)
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at h
    linarith only [(abs_le.mp h).1,hDist,hv]
  have hF : F z ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t
    (dysonGraphEdge t x u v) z (fun i h => hUpper.ne' (by rw [h];simp))
  have hKernel : ContinuousAt (dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c) z :=
    (((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u v)).continuous.continuousAt).inv₀ hF).mul
      (continuousAt_integral_gaussian_vertical_doublePole (dysonStartingPolynomial x) ht
        (dysonGraphEdge t x u v) c hc)
  apply le_of_tendsto (hKernel.norm.tendsto.comp hZ |>.const_mul r)
  filter_upwards [hZSource,hZRe,hZCoord] with n hnSrc hnRe hnCoord
  exact D.radius_mul_norm_vertical_count_le_of_separated k hBand hG hSrc hTarget hK hDirection hd
    hr hP hScale hnSrc hnCoord (hZOff n) hnRe

end
end AggarwalHuang
