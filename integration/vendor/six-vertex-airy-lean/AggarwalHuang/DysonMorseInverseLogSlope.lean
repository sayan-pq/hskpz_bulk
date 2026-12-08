import AggarwalHuang.HolomorphicNearIdentitySlope
import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.ComplexNearbyMorseDirections

/-! # Actual inverse-Morse Cauchy slopes have a bounded principal logarithm -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_dysonSaddleMorse_inverse_deriv_sub_one_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    {ζ : ℂ} (hζ : ζ ∈ G.target) : ‖deriv G.symm ζ-1‖ ≤ (1/7:ℝ) := by
  have hW : G.symm ζ ∈ ball ((u:ℂ)+(v:ℂ)*I) (v/400) := by
    rw [←hSrc]
    exact G.map_target hζ
  have hE := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hW
  have hK : deriv (dysonSaddleMorseCoordinate x t u v) (G.symm ζ) ≠ 0 := by
    intro he
    rw [he,zero_sub,norm_neg,norm_one] at hE
    norm_num at hE
  have hInv := norm_div_sub_one_le_one_seventh (H:=(1:ℂ)) hK (by simpa only [norm_one] using hE)
  rw [(dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hζ).1.deriv]
  simpa only [one_div] using hInv

theorem dysonSaddleMorse_inverse_logSlope_bounds {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    {ζ η : ℂ} (hζ : ζ ∈ closedBall 0 (v/1600)) (hη : η ∈ closedBall 0 (v/1600)) :
    ‖dslope G.symm ζ η-1‖ ≤ (1/4:ℝ) ∧ ‖Complex.log (dslope G.symm ζ η)‖ ≤ (3/8:ℝ) := by
  have hDiff (z : ℂ) (hz : z ∈ closedBall 0 (v/1600)) : DifferentiableAt ℂ G.symm z :=
    (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc (hTarget hz)).1.differentiableAt
  have hClose (z : ℂ) (hz : z ∈ closedBall 0 (v/1600)) : ‖deriv G.symm z-1‖ ≤ (1/4:ℝ) :=
    (norm_dysonSaddleMorse_inverse_deriv_sub_one_le x ht hv hMass hG hSrc (hTarget hz)).trans (by norm_num)
  exact ⟨norm_dslope_sub_one_le_of_deriv_close_on_convex (convex_closedBall (0:ℂ) (v/1600)) hDiff hClose hζ hη,
    norm_log_dslope_le_of_deriv_close_on_convex (convex_closedBall (0:ℂ) (v/1600)) hDiff hClose hζ hη⟩

theorem hasDerivAt_dysonSaddleMorse_inverse_logSlope {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    {ζ η : ℂ} (hζ : ζ ∈ closedBall 0 (v/1600)) (hη : η ∈ closedBall 0 (v/1600)) (hNe : η ≠ ζ) :
    HasDerivAt (fun z : ℂ => Complex.log (dslope G.symm ζ z))
      (deriv G.symm η/(G.symm η-G.symm ζ)-(η-ζ)⁻¹) η := by
  apply hasDerivAt_log_dslope_cauchy_difference (convex_closedBall (0:ℂ) (v/1600))
    (fun z hz => (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc (hTarget hz)).1.differentiableAt)
    (fun z hz => (norm_dysonSaddleMorse_inverse_deriv_sub_one_le x ht hv hMass hG hSrc (hTarget hz)).trans (by norm_num)) hζ hη hNe

end
end AggarwalHuang
