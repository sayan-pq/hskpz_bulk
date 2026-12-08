import AggarwalHuang.DysonSaddlePhaseQuotient
import AggarwalHuang.ComplexHalfLogRoot

/-!
# An exact holomorphic quadratic coordinate at every positive Dyson saddle

This coordinate gives actual steep contours, rather than a formal quadratic
approximation of the phase.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology NNReal

noncomputable section

def dysonSaddleMorseCoordinate {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ) (w : ℂ) : ℂ :=
  (w-((u:ℂ)+(v:ℂ)*I))*halfLogRoot (dysonSaddlePhaseQuotient x t u v w)

theorem dysonSaddleMorseCoordinate_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    let H := dysonSaddleHessian x u v
    let C := dysonSaddleMorseCoordinate x t u v
    DifferentiableOn ℂ C (Metric.ball s (v/100)) ∧ C s = 0 ∧
      (∀ w ∈ Metric.ball s (v/100),
        finiteDysonPhase t y x w-finiteDysonPhase t y x s = H*(C w)^2/2) ∧
      ∀ w ∈ Metric.ball s (v/100), ‖C w-(w-s)‖ ≤ 6/v*‖w-s‖^2 := by
  intro s y H C
  let Q := dysonSaddlePhaseQuotient x t u v
  obtain ⟨hDQ,hQ,hId,hBound⟩ := dysonSaddlePhaseQuotient_properties x ht hv hMass
  change DifferentiableOn ℂ Q (Metric.ball s (v/2)) at hDQ
  change Q s = 1 at hQ
  have hNear (w : ℂ) (hw : w ∈ Metric.ball s (v/100)) :
      ‖Q w-1‖ < 1 ∧ Q w ∈ Complex.slitPlane ∧ Q w ≠ 0 := by
    have hDist : ‖w-s‖ < v/100 := by
      simpa only [dist_eq_norm,s] using Metric.mem_ball.mp hw
    have hB := hBound w (show w ∈ Metric.closedBall s (v/2) from
      by rw [Metric.mem_closedBall,dist_eq_norm]; linarith only [hDist,hv])
    change ‖Q w-1‖ ≤ 6/v*‖w-s‖ at hB
    have hStrict : ‖Q w-1‖ < 1 := by
      have hSmall : 6/v*‖w-s‖ < 1 := by
        rw [show 6/v*‖w-s‖ = (6*‖w-s‖)/v by ring]
        apply (div_lt_iff₀ hv).mpr
        nlinarith only [hDist,hv]
      exact hB.trans_lt hSmall
    have hR : 0 < (Q w).re := by
      have h := Complex.abs_re_le_norm (Q w-1)
      rw [Complex.sub_re,Complex.one_re] at h
      have h' := (abs_le.mp h).1
      linarith only [h',hStrict]
    exact ⟨hStrict,Complex.mem_slitPlane_iff.mpr (Or.inl hR),
      fun he => hR.ne' (by rw [he]; rfl)⟩
  have hDiff (w : ℂ) (hw : w ∈ Metric.ball s (v/100)) : DifferentiableAt ℂ C w := by
    have hD := hDQ.differentiableAt (Metric.isOpen_ball.mem_nhds (show w ∈ Metric.ball s (v/2) from
      Metric.mem_ball.mpr (by have hh := Metric.mem_ball.mp hw; linarith only [hh,hv])))
    exact ((differentiableAt_id.sub_const s).mul
      ((hasDerivAt_halfLogRoot (hNear w hw).2.1).differentiableAt.comp w hD))
  refine ⟨fun w hw => (hDiff w hw).differentiableWithinAt,?_,?_,?_⟩
  · change (s-s)*_ = 0
    rw [sub_self,zero_mul]
  · intro w hw
    change finiteDysonPhase t y x w-finiteDysonPhase t y x s =
      H*((w-s)*halfLogRoot (Q w))^2/2
    rw [mul_pow,halfLogRoot_sq (hNear w hw).2.2]
    simpa only [mul_assoc] using hId w
  · intro w hw
    have hB := hBound w (show w ∈ Metric.closedBall s (v/2) from
      by
        rw [Metric.mem_closedBall,dist_eq_norm]
        have hh := Metric.mem_ball.mp hw
        rw [dist_eq_norm] at hh
        linarith only [hh,hv])
    change ‖Q w-1‖ ≤ 6/v*‖w-s‖ at hB
    change ‖(w-s)*halfLogRoot (Q w)-(w-s)‖ ≤ _
    rw [show (w-s)*halfLogRoot (Q w)-(w-s) = (w-s)*(halfLogRoot (Q w)-1) by ring,norm_mul]
    have h := (norm_halfLogRoot_sub_one_le (hNear w hw).2.2).trans hB
    apply (mul_le_mul_of_nonneg_left h (norm_nonneg (w-s))).trans_eq
    ring

/-- Cauchy's estimate supplies a uniform derivative bound for the exact Morse
coordinate on a smaller, still universal fraction of the height disk. -/
theorem norm_deriv_dysonSaddleMorseCoordinate_sub_one_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {w : ℂ}
    (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) :
    ‖deriv (dysonSaddleMorseCoordinate x t u v) w-1‖ ≤ 1/8 := by
  let s := (u:ℂ)+(v:ℂ)*I
  let C := dysonSaddleMorseCoordinate x t u v
  let g := fun z : ℂ => C z-(z-s)
  let r : ℝ≥0 := ⟨v/400,by positivity⟩
  have hr : 0 < r := by change 0 < v/400; positivity
  obtain ⟨hDiff,hZero,hId,hBound⟩ := dysonSaddleMorseCoordinate_properties x ht hv hMass
  change DifferentiableOn ℂ C (Metric.ball s (v/100)) at hDiff
  have hCenter : w ∈ Metric.ball s (v/100) := by
    apply Metric.mem_ball.mpr
    have hh := Metric.mem_ball.mp hw
    linarith only [hh,hv]
  have hSub (z : ℂ) (hz : z ∈ Metric.closedBall w r) : ‖z-s‖ ≤ v/200 := by
    have hTri := norm_sub_le_norm_sub_add_norm_sub z w s
    have hz' : ‖z-w‖ ≤ v/400 := by
      have h := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at h
      change ‖z-w‖ ≤ v/400 at h
      exact h
    have hw' : ‖w-s‖ < v/400 := by
      simpa only [dist_eq_norm,s] using Metric.mem_ball.mp hw
    linarith only [hTri,hz',hw']
  have hDG : DifferentiableOn ℂ g (Metric.closedBall w r) := by
    intro z hz
    have hz' : z ∈ Metric.ball s (v/100) := by
      rw [Metric.mem_ball,dist_eq_norm]
      have h := hSub z hz
      linarith only [h,hv]
    exact ((hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz')).sub
      (differentiableAt_id.sub_const s)).differentiableWithinAt
  have hB (z : ℂ) (hz : z ∈ Metric.closedBall w r) : ‖g z‖ ≤ 3*v/20000 := by
    have hz' : z ∈ Metric.ball s (v/100) := by
      rw [Metric.mem_ball,dist_eq_norm]
      have h := hSub z hz
      linarith only [h,hv]
    have h := hBound z hz'
    change ‖g z‖ ≤ 6/v*‖z-s‖^2 at h
    have hSq := (sq_le_sq₀ (norm_nonneg (z-s)) (by positivity : 0 ≤ v/200)).mpr (hSub z hz)
    have hMul := mul_le_mul_of_nonneg_left hSq (show 0 ≤ 6/v by positivity)
    apply h.trans (hMul.trans_eq ?_)
    field_simp
    ring
  have hEst := characteristicCauchy_iteratedDeriv_bound hr hDG hB 1
  have hDC := hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hCenter)
  have hDeriv := (hDC.hasDerivAt.sub ((hasDerivAt_id w).sub_const s)).deriv
  change deriv g w = deriv C w-1 at hDeriv
  rw [iteratedDeriv_one,hDeriv] at hEst
  norm_num only [Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at hEst
  change ‖deriv C w-1‖ ≤ _
  apply hEst.trans
  change 3*v/20000*(v/400)⁻¹ ≤ 1/8
  field_simp
  linarith only [hv]

/-- The exact quadratic coordinate has an actual holomorphic inverse on a fixed
saddle-height disk. -/
theorem exists_dysonSaddleMorse_inverse {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    let s := (u:ℂ)+(v:ℂ)*I
    let C := dysonSaddleMorseCoordinate x t u v
    ∃ G : OpenPartialHomeomorph ℂ ℂ,
      (G : ℂ → ℂ) = C ∧ G.source = Metric.ball s (v/400) ∧
      Metric.closedBall 0 (v/1600) ⊆ G.target ∧
      DifferentiableOn ℂ G.symm G.target ∧ G s = 0 := by
  intro s C
  obtain ⟨hDiff,hZero,-,-⟩ := dysonSaddleMorseCoordinate_properties x ht hv hMass
  change C s = 0 at hZero
  have hD (w : ℂ) (hw : w ∈ Metric.ball s (v/400)) : HasDerivAt C (deriv C w) w := by
    have hw' : w ∈ Metric.ball s (v/100) := Metric.mem_ball.mpr (by
      have h := Metric.mem_ball.mp hw
      linarith only [h,hv])
    exact (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw')).hasDerivAt
  have hB (w : ℂ) (hw : w ∈ Metric.ball s (v/400)) : ‖deriv C w-1‖ ≤ ‖(1:ℂ)‖/2 := by
    rw [norm_one]
    exact (norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hw).trans (by norm_num)
  obtain ⟨G,hG,hSrc,hTarget,hInv⟩ := exists_holomorphic_inverse_on_disk
    (show 0 < v/400 by positivity) (by norm_num : (1:ℂ) ≠ 0) hD hB
  refine ⟨G,hG,hSrc,?_,hInv,?_⟩
  · simpa only [hZero,norm_one,one_mul,div_div,show (400:ℝ)*4 = 1600 by norm_num] using hTarget
  · rw [hG]
    exact hZero

end
end AggarwalHuang
