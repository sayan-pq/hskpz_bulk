import AggarwalHuang.DysonSaddleMorseCoordinate

/-!
# Metric control of the actual Dyson Morse coordinate and its inverse
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dysonSaddleMorseCoordinate_sub_norm_bounds {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {w z : ℂ}
    (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hz : z ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) :
    let C := dysonSaddleMorseCoordinate x t u v
    ‖C z-C w‖ ≤ (9/8:ℝ)*‖z-w‖ ∧ ‖z-w‖ ≤ 2*‖C z-C w‖ := by
  intro C
  let s := (u:ℂ)+(v:ℂ)*I
  let R := fun q : ℂ => C q-(q-s)
  obtain ⟨hDiff,-,-,-⟩ := dysonSaddleMorseCoordinate_properties x ht hv hMass
  have hD (q : ℂ) (hq : q ∈ Metric.ball s (v/400)) : HasDerivAt C (deriv C q) q := by
    have hq' : q ∈ Metric.ball s (v/100) := by
      rw [Metric.mem_ball,dist_eq_norm] at hq ⊢
      linarith only [hq,hv]
    exact (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hq')).hasDerivAt
  have hBound (q : ℂ) (hq : q ∈ Metric.ball s (v/400)) : ‖deriv C q-1‖ ≤ (1/8:ℝ) :=
    norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hq
  have hBoundC (q : ℂ) (hq : q ∈ Metric.ball s (v/400)) : ‖deriv C q‖ ≤ (9/8:ℝ) := by
    have h := norm_add_le (deriv C q-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at h
    linarith only [h,hBound q hq]
  have hUpper := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq => (hD q hq).hasDerivWithinAt) hBoundC (convex_ball s (v/400)) hw hz
  have hR (q : ℂ) (hq : q ∈ Metric.ball s (v/400)) : HasDerivAt R (deriv C q-1) q :=
    (hD q hq).sub ((hasDerivAt_id q).sub_const s)
  have hError := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq => (hR q hq).hasDerivWithinAt) hBound (convex_ball s (v/400)) hw hz
  have hTri := norm_sub_le (C z-C w) (R z-R w)
  have hId : (C z-C w)-(R z-R w) = z-w := by dsimp only [R]; ring
  rw [hId] at hTri
  exact ⟨hUpper,by nlinarith only [hTri,hError,norm_nonneg (C z-C w)]⟩

theorem dysonSaddleMorse_inverse_derivative_bound {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    {ζ : ℂ} (hζ : ζ ∈ G.target) :
    let C := dysonSaddleMorseCoordinate x t u v
    HasDerivAt G.symm (deriv C (G.symm ζ))⁻¹ ζ ∧
      ‖(deriv C (G.symm ζ))⁻¹‖ ≤ 2 := by
  intro C
  let s := (u:ℂ)+(v:ℂ)*I
  have hW : G.symm ζ ∈ Metric.ball s (v/400) := by
    rw [← hSrc]
    exact G.map_target hζ
  have hE := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hW
  change ‖deriv C (G.symm ζ)-1‖ ≤ (1/8:ℝ) at hE
  have hN : (7/8:ℝ) ≤ ‖deriv C (G.symm ζ)‖ := by
    have h := norm_add_le (deriv C (G.symm ζ)) (1-deriv C (G.symm ζ))
    rw [add_sub_cancel,norm_one,norm_sub_rev] at h
    linarith only [h,hE]
  have hNZ : deriv C (G.symm ζ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hN)
  obtain ⟨hDiff,-,-,-⟩ := dysonSaddleMorseCoordinate_properties x ht hv hMass
  have hW' : G.symm ζ ∈ Metric.ball s (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm] at hW ⊢
    linarith only [hW,hv]
  have hD := (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hW')).hasDerivAt
  change HasDerivAt C (deriv C (G.symm ζ)) (G.symm ζ) at hD
  have hDG : HasDerivAt (G : ℂ → ℂ) (deriv C (G.symm ζ)) (G.symm ζ) := by
    rw [hG]
    exact hD
  refine ⟨G.hasDerivAt_symm hζ hNZ hDG,?_⟩
  rw [norm_inv,inv_eq_one_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hNZ)).mpr (by linarith only [hN])

end
end AggarwalHuang
