import AggarwalHuang.DysonDescentGraphMorseLocalization
import AggarwalHuang.DysonSingleCutMixedMorseIntegral

/-! # Collisions of a true nearby small-phase ascent lie in the local descent image -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem DysonDescentGraphPhaseData.height_mem_morseRay_image_of_nearby_ascent
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hv₂ : 0 < v₂) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k : ℕ)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x
      (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| < 1/2)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e z : ℂ} {K r q y : ℝ} (hK : 0 < K)
    (hDirection₁ : dysonSaddleHessian x u₁ v₁*d^2=(-K:ℂ))
    (hDirection₂ : dysonSaddleHessian x u₂ v₂*e^2=(-K:ℂ))
    (hd : ‖d‖=1) (he : ‖e‖ ≤ 8/7) (hr : 0 < r)
    (hr₁ : r ≤ v₁/6400) (hr₂ : r ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r)
    (hq : 0 ≤ q) (hqMax : q ≤ K*r^2/2) (hzUpper : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ))
    (hPoint : D.graph.path y=z) :
    y ∈ (fun p : ℝ => (dysonMorseRay G₁ d p).im) '' Ioo (-(10*r)) (10*r) := by
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by
    simpa only [norm_mul,norm_I,one_mul] using he
  have hDir : dysonSaddleHessian x u₂ v₂*(I*e)^2=(((1:ℝ)*K:ℝ):ℂ) := by
    calc
      _= -(dysonSaddleHessian x u₂ v₂*e^2) := by rw [mul_pow,I_sq];ring
      _=_ := by rw [hDirection₂];simp only [one_mul,neg_neg]
  have hPoint₂ := dyson_band_small_phase_real_coordinate_data_of_radius x ht hv₂ hMass₂
    k hBand₂ (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hG₂ hSrc₂ hTarget₂ hK hDir
    hIe hr.le hr₂ hq hqMax hzUpper (by simpa only [Complex.ofReal_one,mul_one] using hPhase)
  let p := dysonMorseRealAxisCoordinate x t u₂ v₂ (I*e) z
  have hRay : z=dysonMorseRay G₂ (I*e) p := hPoint₂.2.2.2.1
  have hp : |p| ≤ r := hPoint₂.2.2.2.2.2
  have hzBall : z ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := by
    rw [hRay]
    exact dysonMorseRay_mem_nearby_saddle_source x ht hv₁ hv₂ hMass₂ G₂
      hG₂ hSrc₂ hTarget₂ hIe hr₁ hr₂ hCenters hp
  have hz : z ∈ G₁.source := hSrc₁ ▸ hzBall
  have hs : stieltjesSpectralPoint u₁ v₁ ∈
      Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) :=
    Metric.mem_ball_self (by positivity)
  have hUpper := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv₁ hMass₁ hs hzBall).1
  have hZero : dysonSaddleMorseCoordinate x t u₁ v₁ (stieltjesSpectralPoint u₁ v₁)=0 :=
    (dysonSaddleMorseCoordinate_properties x ht hv₁ hMass₁).2.1
  rw [hZero,sub_zero] at hUpper
  have hDist₂ := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hr₂ hp
  rw [←hRay] at hDist₂
  change ‖z-stieltjesSpectralPoint u₂ v₂‖ ≤ (16/7:ℝ)*r at hDist₂
  have hDist := norm_sub_le_norm_sub_add_norm_sub z
    (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)
  have hCoord : ‖dysonSaddleMorseCoordinate x t u₁ v₁ z‖ < 10*r := by
    linarith only [hUpper,hDist₂,hDist,hCenters,hr]
  exact D.height_mem_morseRay_image_of_source hG₁ hSrc₁ hK hDirection₁ hd
    hz hzUpper hCoord hPoint

end
end AggarwalHuang
