import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.DysonMorseCycleCoreGeometry
import AggarwalHuang.ComplexNearbyMorseDirections
import AggarwalHuang.NearVerticalCurvePlanarPole

/-! # The local mixed Morse curve is uniformly transverse -/

namespace AggarwalHuang

open Complex Set

noncomputable section

def dysonMixedMorseCurve {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ) (q : ℝ) : ℂ :=
  dysonSaddleMorseCoordinate x t u v (G.symm ((q:ℂ)*(I*e)))/d

theorem dyson_mixed_morse_curve_point_data {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ q : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget : Metric.closedBall 0 (v₂/1600) ⊆ G.target)
    {e : ℂ} (he : ‖e‖ ≤ (8/7:ℝ)) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hq : |q| ≤ ρ) :
    (q:ℂ)*(I*e) ∈ G.target ∧
      G.symm ((q:ℂ)*(I*e)) ∈ Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400) ∧
      G.symm ((q:ℂ)*(I*e)) ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := by
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let C₂ := dysonSaddleMorseCoordinate x t u₂ v₂
  let ζ := (q:ℂ)*(I*e)
  let z := G.symm ζ
  have hζNorm : ‖ζ‖ ≤ (8/7:ℝ)*ρ := by
    dsimp only [ζ]
    rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := mul_le_mul hq he (norm_nonneg e) hρ.le
    nlinarith only [h]
  have hζ : ζ ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith only [hζNorm,hρ₂,hv₂])
  have hz₂ : z ∈ Metric.ball s₂ (v₂/400) := by
    rw [← hSrc]
    exact G.map_target hζ
  have hs₂ : s₂ ∈ Metric.ball s₂ (v₂/400) := by rw [Metric.mem_ball,dist_self];positivity
  have hC₂Zero : C₂ s₂=0 := (dysonSaddleMorseCoordinate_properties x ht hv₂ hMass₂).2.1
  have hC₂Z : C₂ z=ζ := by
    change dysonSaddleMorseCoordinate x t u₂ v₂ (G.symm ζ)=ζ
    rw [← hG]
    exact G.right_inv hζ
  have hZNorm := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv₂ hMass₂ hs₂ hz₂).2
  change ‖z-s₂‖ ≤ 2*‖C₂ z-C₂ s₂‖ at hZNorm
  rw [hC₂Z,hC₂Zero,sub_zero] at hZNorm
  have hZDist : ‖z-s₁‖ ≤ (23/7:ℝ)*ρ := by
    have hTri := norm_sub_le_norm_sub_add_norm_sub z s₂ s₁
    nlinarith only [hTri,hZNorm,hζNorm,hCenters]
  have hz₁ : z ∈ Metric.ball s₁ (v₁/400) := by
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [hZDist,hρ₁,hv₁]
  exact ⟨hζ,hz₂,hz₁⟩

theorem dyson_mixed_morse_curve_derivative {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ q : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget : Metric.closedBall 0 (v₂/1600) ⊆ G.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hq : |q| ≤ ρ) :
    ∃ V : ℂ,HasDerivAt (dysonMixedMorseCurve x t u₁ v₁ G d e) V q ∧ ‖V-I‖ ≤ (3/4:ℝ) := by
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let C₁ := dysonSaddleMorseCoordinate x t u₁ v₁
  let C₂ := dysonSaddleMorseCoordinate x t u₂ v₂
  let ζ := (q:ℂ)*(I*e)
  let z := G.symm ζ
  obtain ⟨hζ,hz₂,hz₁⟩ := dyson_mixed_morse_curve_point_data x ht hv₁ hv₂ hMass₂
    G hG hSrc hTarget he hρ hρ₁ hρ₂ hCenters hq
  have hInv := dysonSaddleMorse_inverse_derivative_bound x ht hv₂ hMass₂ hG hSrc hζ
  let A := deriv C₁ z
  let B := deriv C₂ z
  have hA : ‖A-1‖ ≤ (1/8:ℝ) := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv₁ hMass₁ hz₁
  have hB : ‖B-1‖ ≤ (1/8:ℝ) := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv₂ hMass₂ hz₂
  have hInvBound : ‖B⁻¹‖ ≤ 2 := hInv.2
  have hTransfer := norm_transferred_nearby_direction_sub_le
    (norm_inverse_ratio_sub_one_le_half hA hB hInvBound) hNear he
  have hDζ : HasDerivAt (fun r : ℝ => (r:ℂ)*(I*e)) (I*e) q := by
    simpa only [id_eq,Complex.ofReal_one,one_mul] using (hasDerivAt_id q).ofReal_comp.mul_const (I*e)
  have hDZ := hInv.1.scomp q hDζ
  have hz₁' : z ∈ Metric.ball s₁ (v₁/100) := by
    rw [Metric.mem_ball,dist_eq_norm] at hz₁ ⊢
    linarith only [hz₁,hv₁]
  have hDC := ((dysonSaddleMorseCoordinate_properties x ht hv₁ hMass₁).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hz₁')).hasDerivAt
  have hDF := (hDC.scomp q hDZ).div_const d
  let V := (I*(A*B⁻¹*e))/d
  have hDF' : HasDerivAt (dysonMixedMorseCurve x t u₁ v₁ G d e) V q := by
    convert hDF using 1
    · rfl
    · simp only [V,A,B,C₁,C₂,z,ζ,smul_eq_mul]
      ring
  refine ⟨V,hDF',?_⟩
  have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
  have hId : V-I=I*((A*B⁻¹*e-d)/d) := by dsimp only [V];field_simp
  rw [hId,norm_mul,norm_I,one_mul,norm_div,hd,div_one]
  linarith only [hTransfer]

end
end AggarwalHuang
