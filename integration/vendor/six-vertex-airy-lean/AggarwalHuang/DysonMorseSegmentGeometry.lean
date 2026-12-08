import AggarwalHuang.DysonMorseSteepSegments

/-!
# Quantitative graph geometry of the actual local steep segments
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem norm_dysonMorse_inverse_velocity_sub_direction_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b : ℂ) (hb : ‖b‖ = 1) {q : ℝ} (hq : |q| ≤ v/1600) :
    let C := dysonSaddleMorseCoordinate x t u v
    ‖b*(deriv C (G.symm ((q:ℂ)*b)))⁻¹-b‖ ≤ (1/4:ℝ) := by
  intro C
  let A := deriv C (G.symm ((q:ℂ)*b))
  have hMem : (q:ℂ)*b ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hb,mul_one]
    exact hq)
  have hW : G.symm ((q:ℂ)*b) ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) := by
    rw [← hSrc]
    exact G.map_target hMem
  have hE := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hW
  change ‖A-1‖ ≤ (1/8:ℝ) at hE
  have hNZ : A ≠ 0 := by
    intro he
    rw [he,zero_sub,norm_neg,norm_one] at hE
    norm_num at hE
  have hInv := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hMem).2
  change ‖A⁻¹‖ ≤ 2 at hInv
  change ‖b*A⁻¹-b‖ ≤ _
  rw [show b*A⁻¹-b = b*A⁻¹*(1-A) by field_simp,norm_mul,norm_mul,hb,one_mul,norm_sub_rev]
  have h := mul_le_mul hInv hE (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  norm_num at h ⊢
  exact h

/-- A direction with a positive component stays a graph in that coordinate
under the actual inverse Morse map, with a uniform lower speed. -/
theorem dysonMorse_inverse_ray_projected_growth {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b : ℂ) (hb : ‖b‖ = 1) (P : ℂ →L[ℝ] ℝ)
    (hP : ∀ z : ℂ, |P z| ≤ ‖z‖) (hPb : (1/2:ℝ) ≤ P b)
    {q r : ℝ} (hq : |q| ≤ v/1600) (hr : |r| ≤ v/1600) (hqr : q ≤ r) :
    (r-q)/4 ≤ P (G.symm ((r:ℂ)*b))-P (G.symm ((q:ℂ)*b)) := by
  let C := dysonSaddleMorseCoordinate x t u v
  let V := fun a : ℝ => b*(deriv C (G.symm ((a:ℂ)*b)))⁻¹
  let f := fun a : ℝ => P (G.symm ((a:ℂ)*b))-a/4
  have hRange (a : ℝ) (ha : a ∈ Icc q r) : |a| ≤ v/1600 := by
    exact abs_le.mpr ⟨(abs_le.mp hq).1.trans ha.1,ha.2.trans (abs_le.mp hr).2⟩
  have hD (a : ℝ) (ha : a ∈ Icc q r) : HasDerivAt f (P (V a)-1/4) a := by
    have hRay := hasDerivAt_dysonMorse_inverse_ray x ht hv hMass hG hSrc hTarget b hb (hRange a ha)
    have h := P.hasFDerivAt.comp_hasDerivAt a hRay
    exact h.sub ((hasDerivAt_id a).div_const 4)
  have hNonneg (a : ℝ) (ha : a ∈ Icc q r) : 0 ≤ P (V a)-1/4 := by
    have hVel := norm_dysonMorse_inverse_velocity_sub_direction_le x ht hv hMass hG hSrc hTarget b hb (hRange a ha)
    change ‖V a-b‖ ≤ (1/4:ℝ) at hVel
    have h := (hP (V a-b)).trans hVel
    rw [map_sub] at h
    have h' := (abs_le.mp h).1
    linarith only [h',hPb]
  have hMono : MonotoneOn f (Icc q r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun a ha => (hD a ha).continuousAt.continuousWithinAt)
    · intro a ha
      exact (hD a (interior_subset ha)).differentiableAt.differentiableWithinAt
    · intro a ha
      rw [(hD a (interior_subset ha)).deriv]
      exact hNonneg a (interior_subset ha)
  have h := hMono ⟨le_rfl,hqr⟩ ⟨hqr,le_rfl⟩ hqr
  dsimp only [f] at h
  linarith only [h]

end
end AggarwalHuang
